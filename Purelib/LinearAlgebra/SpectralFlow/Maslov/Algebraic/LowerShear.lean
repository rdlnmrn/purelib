module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Inventory
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.GapConstancy
import Purelib.LinearAlgebra.Symplectic.FrameClosure
import Purelib.LinearAlgebra.Matrix.Determinant.BlockSchur
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Coefficients
import Purelib.LinearAlgebra.Matrix.Blocks.Multiplication
import Purelib.LinearAlgebra.Matrix.Determinant.Block
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace.Row
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize
import Purelib.LinearAlgebra.Matrix.Rectangular.Blocks
import Purelib.LinearAlgebra.Matrix.Rectangular.Identity
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.ActionGap
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Algebra.Field.Squares
import Purelib.Algebra.Ring.Multiplication
import Purelib.RootIsolation.Sturm.Count.Comparison
import Purelib.RootIsolation.Sturm.Count.Interior

/-! The Hermitian form comparing two vertical charts related by a lower shear. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_neg normSq_mul normSq_conj)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Blocks (block block_ll block_lr block_rl block_rr)
open Multiplication (mul)
open Determinant.Laplace
open Hermitian Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Symplectic
open Purelib.RootIsolation.Sturm.Count
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

variable {n : Nat}

private theorem eval_block (a b c d : PolyMatrix n) (z : Canonical) :
    Evaluation.evalMatrix z (block a b c d) = block (Evaluation.evalMatrix z a)
      (Evaluation.evalMatrix z b) (Evaluation.evalMatrix z c) (Evaluation.evalMatrix z d) := by
  apply Rectangular.ext
  intro i j
  rcases Purelib.Data.Fin.addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases Purelib.Data.Fin.addCases_split j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    rw [Evaluation.evalMatrix_apply] <;>
    first | rw [block_ll, block_ll, Evaluation.evalMatrix_apply]
          | rw [block_lr, block_lr, Evaluation.evalMatrix_apply]
          | rw [block_rl, block_rl, Evaluation.evalMatrix_apply]
          | rw [block_rr, block_rr, Evaluation.evalMatrix_apply]

/-- Polynomial comparison form with blocks C, Y, Y* and −Y*X on the original interval. -/
@[expose] def shearComparisonPiece (p : LagrangianPiece n) (C : SquareMatrix Canonical n) : RawPiece (n + n) where
  start := p.start
  stop := p.stop
  entries := block (constPolyMatrix C) p.yEntries (Algebra.polyAdjoint p.yEntries)
    (matrixOfFn fun i j => -((crossingFormPiece p).entries i j))

private theorem comparison_eval (p : LagrangianPiece n) (C : SquareMatrix Canonical n) (t : Rational) :
    (shearComparisonPiece p C).eval t = block C (p.evalY t) (adjoint (p.evalY t))
      (Rectangular.neg ((crossingFormPiece p).eval t)) := by
  unfold shearComparisonPiece RawPiece.eval
  rw [eval_block, eval_constPolyMatrix, Algebra.eval_polyAdjoint]
  congr 1
  apply Rectangular.ext
  intro i j
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, DensePolynomial.eval_neg, Rectangular.neg,
    Rectangular.ofFn_apply, Evaluation.evalMatrix_apply]

/-- A Hermitian shear gives a coefficientwise Hermitian comparison form. -/
theorem shearComparisonPiece_hermitian (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C) :
    CoefficientHermitian (shearComparisonPiece p C) := by
  apply RawPiece.coefficientHermitian_of_eval
  intro t
  rw [comparison_eval]
  apply (isHermitian_iff_adjoint _).2
  rw [adjoint_block, (isHermitian_iff_adjoint _).1 hc]
  have hq := (crossingFormPiece p).eval_hermitian (crossingFormPiece_hermitian p) t
  congr 1
  · exact adjoint_adjoint _
  · apply Rectangular.ext
    intro i j
    rw [adjoint_apply, Rectangular.neg, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
    exact congrArg Neg.neg (hq i j).symm

private theorem shear_vertical (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (t : Rational) : (p.applySymplectic (.lowerShear C hc)).evalY t =
      Rectangular.add (Rectangular.mul C (p.evalX t)) (p.evalY t) := by
  have eq := (p.applySymplectic_eval (.lowerShear C hc) t).2
  change _ = SquareMatrix.add (mul C (p.evalX t)) (mul Multiplication.identity (p.evalY t)) at eq
  rw [identity_mul] at eq
  rw [eq]
  apply Rectangular.ext
  intro i j
  rw [SquareMatrix.add_apply, Rectangular.add, Rectangular.ofFn_apply]
  rfl

private theorem comparison_det_square (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (t : Rational) :
    (Algebraic.detPoly (shearComparisonPiece p C)).eval t * (Algebraic.detPoly (shearComparisonPiece p C)).eval t =
      (Algebraic.detPoly (yGramPiece p)).eval t *
      (Algebraic.detPoly (yGramPiece (p.applySymplectic (.lowerShear C hc)))).eval t := by
  let h := (shearComparisonPiece p C).eval t
  let d := scalarDeterminant (n + n) h
  let y := p.evalY t
  let z := (p.applySymplectic (.lowerShear C hc)).evalY t
  have square : d ^ 2 = (scalarDeterminant n z * scalarDeterminant n (adjoint y)) ^ 2 := by
    dsimp only [d, h, z, y]
    rw [pow_two, pow_two, comparison_eval, crossingFormPiece_eval, shear_vertical]
    exact scalarDeterminant_block_negProduct_sq C (p.evalY t) (adjoint (p.evalY t)) (p.evalX t)
  have absEq : normSq d = normSq (scalarDeterminant n z * scalarDeterminant n (adjoint y)) := by
    rcases Purelib.Algebra.Field.Squares.eq_or_eq_neg_of_square_eq square with eq | eq
    · rw [eq]
    · rw [eq, normSq_neg]
  have real : d.im = 0 := Algebraic.hermitian_determinant_im_zero
    ((shearComparisonPiece p C).eval_hermitian (shearComparisonPiece_hermitian p hc) t)
  rw [Algebraic.detPoly_eval, detPoly_yGramPiece_eval, detPoly_yGramPiece_eval]
  change d.re * d.re = normSq (scalarDeterminant n y) * normSq (scalarDeterminant n z)
  calc
    _ = normSq d := by change _ = d.re ^ 2 + d.im ^ 2; rw [real, pow_two, pow_two, zero_mul, add_zero]
    _ = _ := absEq.trans (by rw [normSq_mul, scalarDeterminant_adjoint, normSq_conj, mul_comm])

/-- Inertia of the doubled comparison form is constant wherever both vertical charts pass their Sturm checks. -/
theorem shearComparison_inertia_eq (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (clear : VerticalSturmClear p) (sheared : VerticalSturmClear (p.applySymplectic (.lowerShear C hc)))
    {x y : Rational} (hx : p.start ≤ x ∧ x ≤ p.stop) (hy : p.start ≤ y ∧ y ≤ p.stop) :
    let h := shearComparisonPiece_hermitian p hc
    ((shearComparisonPiece p C).prepareAt h x).diagonalization.signCounts =
      ((shearComparisonPiece p C).prepareAt h y).diagonalization.signCounts := by
  let cell : Rat.Interval.Proper.Cell := ⟨⟨p.start, p.stop, p.ordered.le⟩, p.ordered⟩
  obtain ⟨al, ar⟩ := endpoints_clear_of_count_zero cell.interval clear.2 clear.1
  obtain ⟨bl, br⟩ := endpoints_clear_of_count_zero cell.interval sheared.2 sheared.1
  obtain ⟨lo, _, count⟩ := clear_of_square_eq_product cell (comparison_det_square p hc) al ar clear.2 bl br sheared.2
  exact Algebraic.inertia_eq_of_det_count_zero_on _ _ cell (.inl lo) count hx hy

private abbrev zeros (n : Nat) : SquareMatrix Canonical n := Rectangular.ofFn fun _ _ => 0
private abbrev unit (n : Nat) : SquareMatrix Canonical n := Multiplication.scaleIdentity 1

private theorem graphBasis_adjoint (x : SquareMatrix Canonical n) :
    adjoint (block x (zeros n) (unit n) (unit n)) = block (adjoint x) (unit n) (zeros n) (unit n) := by
  rw [adjoint_block, rectangularAdjoint_zero, adjoint_unit]
  exact congrArg (fun b => block (adjoint x) b (zeros n) (unit n)) adjoint_unit

private theorem graphBasis_regular (x : SquareMatrix Canonical n) (regular : scalarDeterminant n x ≠ 0) :
    scalarDeterminant (n + n) (block x (zeros n) (unit n) (unit n)) ≠ 0 := by
  intro singular
  have det := scalarDeterminant_adjoint (block x (zeros n) (unit n) (unit n))
  rw [singular, Gaussian.Basic.conj_zero, graphBasis_adjoint, scalarDeterminant_blockUpper,
    scalarDeterminant_adjoint, show scalarDeterminant n (unit n) = 1 from scalarDeterminant_identity n, mul_one] at det
  exact Canonical.conj_ne_zero regular det

private theorem shear_horizontal (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (t : Rational) : (p.applySymplectic (.lowerShear C hc)).evalX t = p.evalX t := by
  have eq := (p.applySymplectic_eval (.lowerShear C hc) t).1
  change _ = SquareMatrix.add (mul Multiplication.identity (p.evalX t))
    (Rectangular.mul (zeros n) (p.evalY t)) at eq
  rw [identity_mul, Rectangular.zeros_mul] at eq
  rw [eq]
  apply Rectangular.ext
  intro i j
  rw [SquareMatrix.add_apply, Rectangular.ofFn_apply, add_zero]

private theorem comparison_congruence (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (t : Rational) :
    let x := p.evalX t
    let s := block x (zeros n) (unit n) (unit n)
    let q := (crossingFormPiece p).eval t
    let qs := (crossingFormPiece (p.applySymplectic (.lowerShear C hc))).eval t
    mul (mul (adjoint s) ((shearComparisonPiece p C).eval t)) s =
      block qs (zeros n) (zeros n) (Rectangular.neg q) := by
  intro x s q qs
  let y := p.evalY t
  let z := (p.applySymplectic (.lowerShear C hc)).evalY t
  have zread : z = Rectangular.add (Rectangular.mul C x) y := shear_vertical p hc t
  have isotropic : Rectangular.mul (adjoint x) y = q := (p.isotropic t).trans (crossingFormPiece_eval p t).symm
  have shearedIso : Rectangular.mul (adjoint x) z = qs := by
    dsimp only [x, z, qs]
    rw [← shear_horizontal p hc t, crossingFormPiece_eval]
    exact (p.applySymplectic (.lowerShear C hc)).isotropic t
  have first : mul ((shearComparisonPiece p C).eval t) s = block z y (zeros n) (Rectangular.neg q) := by
    dsimp only [s]
    rw [comparison_eval, Blocks.block_mul]
    congr 1 <;> apply Rectangular.ext <;> intro i j <;> rw [Rectangular.ofFn_apply, Rectangular.mul_unit]
    · rw [zread, Rectangular.add, Rectangular.ofFn_apply]
    · rw [Rectangular.mul_zeros, Rectangular.ofFn_apply, zero_add]
    · rw [Rectangular.neg, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      change Rectangular.mul (adjoint y) x i j + -(q i j) = 0
      dsimp only [q]; rw [crossingFormPiece_eval]; exact add_neg_cancel _
    · rw [Rectangular.mul_zeros, Rectangular.ofFn_apply, zero_add]
  rw [Multiplication.mul_assoc, first, graphBasis_adjoint, Blocks.block_mul]
  congr 1 <;> apply Rectangular.ext <;> intro i j <;> rw [Rectangular.ofFn_apply]
  · rw [Rectangular.unit_mul, Rectangular.ofFn_apply, add_zero, shearedIso]
  · rw [Rectangular.unit_mul, isotropic, Rectangular.neg, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
      add_neg_cancel]
  · rw [Rectangular.zeros_mul, Rectangular.unit_mul, Rectangular.ofFn_apply, zero_add]
  · rw [Rectangular.zeros_mul, Rectangular.unit_mul, Rectangular.ofFn_apply, zero_add]

/-- At a regular horizontal block, the comparison form counts the negative sheared directions
and the positive original directions. The vertical blocks may have kernels. -/
theorem shearComparison_negative (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (t : Rational) (regular : scalarDeterminant n (p.evalX t) ≠ 0) :
    let ps := p.applySymplectic (.lowerShear C hc)
    ((shearComparisonPiece p C).prepareAt (shearComparisonPiece_hermitian p hc) t).diagonalization.signCounts.negative =
      ((crossingFormPiece ps).prepareAt (crossingFormPiece_hermitian ps) t).diagonalization.signCounts.negative +
      ((crossingFormPiece p).prepareAt (crossingFormPiece_hermitian p) t).diagonalization.signCounts.positive := by
  intro ps
  let piece := shearComparisonPiece p C
  let q := (crossingFormPiece p).eval t
  let qs := (crossingFormPiece ps).eval t
  let d := (piece.prepareAt (shearComparisonPiece_hermitian p hc) t).diagonalization
  let orig := ((crossingFormPiece p).prepareAt (crossingFormPiece_hermitian p) t).diagonalization
  let sheared := ((crossingFormPiece ps).prepareAt (crossingFormPiece_hermitian ps) t).diagonalization
  let h := piece.eval_hermitian (shearComparisonPiece_hermitian p hc) t
  let hq := (crossingFormPiece p).eval_hermitian (crossingFormPiece_hermitian p) t
  let hs := (crossingFormPiece ps).eval_hermitian (crossingFormPiece_hermitian ps) t
  let s := block (p.evalX t) (zeros n) (unit n) (unit n)
  let raw := Inverse.ExactPivotInverse.invert s (leftKernel_zero_of_determinant_ne_zero s
    (by decide +kernel) (graphBasis_regular _ regular))
  let form := mul (mul (adjoint s) (piece.eval t)) s
  let dg := Diagonalization.build form (congruence s h)
  have same := Diagonalization.signCounts_congruence h (raw.inverse.normalize raw.scalar_nonzero) rfl d dg
  have negative : Rectangular.neg q = Arithmetic.scale (⟨-1, 0⟩ : Canonical) q := by
    apply Rectangular.ext
    intro i j
    rw [Rectangular.neg, Rectangular.ofFn_apply, Arithmetic.scale_apply,
      show (⟨-1, 0⟩ : Canonical) = -1 by decide +kernel, Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul]
  have split (M : SquareMatrix Canonical (n + n))
      (eq : M = block qs (zeros n) (zeros n) (Arithmetic.scale (⟨-1, 0⟩ : Canonical) q)) (dm : Diagonalization M) :
      dm.signCounts.negative = sheared.signCounts.negative + orig.signCounts.positive := by
    subst M
    let hn := isHermitian_scale_real hq (-1)
    let dn := Diagonalization.build _ hn
    rw [Diagonalization.signCounts_blockDiagonal hs hn sheared dn dm,
      Diagonalization.signCounts_scale_neg hq (show (-1 : Rational) < 0 by decide) orig dn]
    rfl
  change d.signCounts.negative = _
  rw [same]
  exact split form ((comparison_congruence p hc t).trans (congrArg (block qs (zeros n) (zeros n)) negative)) dg

private abbrev comparisonOffset (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (t : Rational) : Int :=
  (((shearComparisonPiece p C).prepareAt (shearComparisonPiece_hermitian p hc) t).diagonalization.signCounts.negative :
    Int) - n

private theorem offset_at_regular (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (t : Rational) (regular : (Algebraic.detPoly (crossingFormPiece p)).eval t ≠ 0) :
    let ps := p.applySymplectic (.lowerShear C hc)
    (((crossingFormPiece ps).prepareAt (crossingFormPiece_hermitian ps) t).diagonalization.signCounts.negative : Int) -
      ((crossingFormPiece p).prepareAt (crossingFormPiece_hermitian p) t).diagonalization.signCounts.negative =
        comparisonOffset p hc t := by
  have h := (crossingFormPiece p).eval_hermitian (crossingFormPiece_hermitian p) t
  let d := ((crossingFormPiece p).prepareAt (crossingFormPiece_hermitian p) t).diagonalization
  have det : scalarDeterminant n ((crossingFormPiece p).eval t) ≠ 0 :=
    fun eq => regular ((Algebraic.detPoly_zero_iff _ (crossingFormPiece_hermitian p) t).2 eq)
  have nx : scalarDeterminant n (p.evalX t) ≠ 0 := by
    intro eq
    apply det
    rw [crossingFormPiece_eval, scalarDeterminant_mul, eq, mul_zero]
  have total := d.signCounts_total
  have nullity := Diagonalization.zeroCount_eq_zero_of_det_ne_zero h d det
  dsimp only [comparisonOffset]
  rw [shearComparison_negative p hc t nx]
  dsimp only [d] at total nullity
  omega0

open Rat.Fraction.Order in
private theorem enter_offset (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (a : MaslovPieceInventory p) (b : MaslovPieceInventory (p.applySymplectic (.lowerShear C hc))) :
    ∃ t, (p.start ≤ t ∧ t ≤ p.stop) ∧ (b.enter : Int) - a.enter = comparisonOffset p hc t := by
  obtain ⟨u, hu, au⟩ := a.enter_regular_on_interval
  obtain ⟨v, hv, bv⟩ := b.enter_on_interval
  let hi := min u (min v p.stop)
  have good : p.start < hi := Basic.lt_min hu (Basic.lt_min hv p.ordered)
  let span : Rat.Interval.Bounds := ⟨p.start, hi, good.le⟩
  let t := Rat.Interval.Bisection.midpoint span
  have lo : p.start < t := Rat.Interval.Bisection.lower_lt_midpoint span good
  have top : t < hi := Rat.Interval.Bisection.midpoint_lt_upper span good
  have eq := au t lo (top.trans_le (Basic.min_le_left _ _))
  have next := top.trans_le (Basic.min_le_right u (min v p.stop))
  refine ⟨t, ⟨lo.le, (next.trans_le (Basic.min_le_right _ _)).le⟩, ?_⟩
  rw [eq.2, bv t lo (next.trans_le (Basic.min_le_left _ _))]
  exact offset_at_regular p hc t eq.1

open Rat.Fraction.Order in
private theorem leave_offset (p : LagrangianPiece n) {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (a : MaslovPieceInventory p) (b : MaslovPieceInventory (p.applySymplectic (.lowerShear C hc))) :
    ∃ t, (p.start ≤ t ∧ t ≤ p.stop) ∧ (b.leave : Int) - a.leave = comparisonOffset p hc t := by
  obtain ⟨u, hu, au⟩ := a.leave_regular_on_interval
  obtain ⟨v, hv, bv⟩ := b.leave_on_interval
  let lo := max u (max v p.start)
  have good : lo < p.stop := Basic.max_lt hu (Basic.max_lt hv p.ordered)
  let span : Rat.Interval.Bounds := ⟨lo, p.stop, good.le⟩
  let t := Rat.Interval.Bisection.midpoint span
  have low : lo < t := Rat.Interval.Bisection.lower_lt_midpoint span good
  have top : t < p.stop := Rat.Interval.Bisection.midpoint_lt_upper span good
  have eq := au t ((Basic.le_max_left _ _).trans_lt low) top
  have next := (Basic.le_max_right u (max v p.start)).trans_lt low
  refine ⟨t, ⟨((Basic.le_max_right _ _).trans_lt next).le, top.le⟩, ?_⟩
  rw [eq.2, bv t ((Basic.le_max_left _ _).trans_lt next) top]
  exact offset_at_regular p hc t eq.1

private theorem offset_join {p q : LagrangianPiece n} {C : SquareMatrix Canonical n} (hc : IsHermitian C)
    (hx : p.evalX p.stop = q.evalX q.start) (hy : p.evalY p.stop = q.evalY q.start) :
    comparisonOffset p hc p.stop = comparisonOffset q hc q.start := by
  have eq : (shearComparisonPiece p C).eval p.stop = (shearComparisonPiece q C).eval q.start := by
    rw [comparison_eval, comparison_eval, crossingFormPiece_eval, crossingFormPiece_eval, hx, hy]
  have read {A B : SquareMatrix Canonical (n + n)} (same : A = B) (h : IsHermitian A)
      (a : Diagonalization A) (b : Diagonalization B) : a.signCounts = b.signCounts := by
    subst B
    exact Diagonalization.signCounts_eq h a b
  exact congrArg (fun counts : SignCounts => (counts.negative : Int) - n)
    (read eq ((shearComparisonPiece p C).eval_hermitian (shearComparisonPiece_hermitian p hc) p.stop) _ _)

private theorem path_offset {C : SquareMatrix Canonical n} (hc : IsHermitian C) :
    ∀ {p : LagrangianPiece n} {tail : List (LagrangianPiece n)} (path : LagrangianPath (p :: tail)),
      (∀ r ∈ p :: tail, VerticalSturmClear r) →
      (∀ r ∈ p :: tail, VerticalSturmClear (r.applySymplectic (.lowerShear C hc))) →
      ∀ {x y}, (p.start ≤ x ∧ x ≤ p.stop) → (path.lastPiece.start ≤ y ∧ y ≤ path.lastPiece.stop) →
        comparisonOffset p hc x = comparisonOffset path.lastPiece hc y
  | p, _, .single _, clear, after, _, _, hx, hy => congrArg (fun counts : SignCounts => (counts.negative : Int) - n)
      (shearComparison_inertia_eq p hc (clear _ (.head _)) (after _ (.head _)) hx hy)
  | p, _, .cons _ q _ xmatch ymatch rest, clear, after, _, _, hx, hy => by
    have first := congrArg (fun counts : SignCounts => (counts.negative : Int) - n)
      (shearComparison_inertia_eq p hc (clear _ (.head _)) (after _ (.head _)) hx ⟨p.ordered.le, le_rfl⟩)
    exact first.trans ((offset_join hc xmatch ymatch).trans (path_offset hc rest
      (fun r m => clear r (.tail p m)) (fun r m => after r (.tail p m)) ⟨le_rfl, q.ordered.le⟩ hy))

/-- Lower shearing preserves nonvanishing of crossing determinants whenever the sheared vertical chart is clear. -/
theorem CrossingDeterminantsNonzero.lowerShear {pieces : List (LagrangianPiece n)}
    (nz : CrossingDeterminantsNonzero pieces) (C : SquareMatrix Canonical n) (hc : IsHermitian C)
    (after : ∀ q ∈ pieces.map (LagrangianPiece.applySymplectic (.lowerShear C hc)), VerticalSturmClear q) :
    CrossingDeterminantsNonzero (pieces.map (LagrangianPiece.applySymplectic (.lowerShear C hc))) := by
  let S := SymplecticBlock.lowerShear C hc
  intro r mem
  obtain ⟨q, hq, rfl⟩ := Purelib.Data.List.Map.mem_map.mp mem
  obtain ⟨u, hu, read⟩ := (maslovPieceInventory q (nz q hq)).enter_regular_on_interval
  let hi := min u q.stop
  have good : q.start < hi := Rat.Fraction.Order.Basic.lt_min hu q.ordered
  let span : Rat.Interval.Bounds := ⟨q.start, hi, good.le⟩
  let t := Rat.Interval.Bisection.midpoint span
  have lo : q.start < t := Rat.Interval.Bisection.lower_lt_midpoint span good
  have top : t < hi := Rat.Interval.Bisection.midpoint_lt_upper span good
  have regQ : (Algebraic.detPoly (crossingFormPiece q)).eval t ≠ 0 :=
    (read t lo (top.trans_le (Rat.Fraction.Order.Basic.min_le_left _ _))).1
  have detX : scalarDeterminant n (q.evalX t) ≠ 0 := by
    intro zx
    apply regQ
    apply (Algebraic.detPoly_zero_iff _ (crossingFormPiece_hermitian q) t).2
    rw [crossingFormPiece_eval, scalarDeterminant_mul, zx, mul_zero]
  have inside : (q.applySymplectic S).start ≤ t ∧ t ≤ (q.applySymplectic S).stop :=
    ⟨lo.le, (top.trans_le (Rat.Fraction.Order.Basic.min_le_right _ _)).le⟩
  have detY : scalarDeterminant n ((q.applySymplectic S).evalY t) ≠ 0 :=
    vertical_det_ne_zero_of_sturm_clear (q.applySymplectic S)
      (after _ (Purelib.Data.List.Map.mem_map.mpr ⟨q, hq, rfl⟩)) inside
  have detXS : scalarDeterminant n ((q.applySymplectic S).evalX t) ≠ 0 := by
    have eqX : (q.applySymplectic S).evalX t = q.evalX t := by
      have h := (q.applySymplectic_eval S t).1
      change _ = SquareMatrix.add (mul Multiplication.identity (q.evalX t))
        (mul (matrixOfFn fun _ _ => (0 : Canonical)) (q.evalY t)) at h
      rw [h, identity_mul, show mul (matrixOfFn fun _ _ => (0 : Canonical)) (q.evalY t) =
        matrixOfFn fun _ _ => 0 from Rectangular.zeros_mul (q.evalY t)]
      apply matrix_ext
      intro i j
      rw [SquareMatrix.add_apply, matrixOfFn_apply, add_zero]
    rwa [eqX]
  have regS : (Algebraic.detPoly (crossingFormPiece (q.applySymplectic S))).eval t ≠ 0 :=
    fun z => detXS ((crossingForm_det_zero_iff (q.applySymplectic S) t detY).1 z)
  exact DensePolynomial.isZero_false_of_eval_ne regS

/-- Lower shearing preserves the algebraic Maslov count on a matched path if both vertical charts are clear.

The outer endpoints and all internal joins can be crossing parameters. -/
theorem maslovAlgebraicTotal_lowerShear {p : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: tail)) (nz : CrossingDeterminantsNonzero (p :: tail))
    (C : SquareMatrix Canonical n) (hc : IsHermitian C) (clear : ∀ q ∈ p :: tail, VerticalSturmClear q)
    (after : ∀ q ∈ (p :: tail).map (LagrangianPiece.applySymplectic (.lowerShear C hc)), VerticalSturmClear q) :
    maslovAlgebraicTotal (path.applySymplectic (.lowerShear C hc)) (nz.lowerShear C hc after) =
      maslovAlgebraicTotal path nz := by
  let valid := nz.lowerShear C hc after
  let S := SymplecticBlock.lowerShear C hc
  let a := maslovChainInventory path nz
  let b := maslovChainInventory (path.applySymplectic S) valid
  obtain ⟨x, hx, first⟩ := enter_offset p hc a.first b.first
  have last_read {A B : RawPiece n} {hA : CoefficientHermitian A} {hB : CoefficientHermitian B}
      (ea : A = crossingFormPiece path.lastPiece) (eb : B = crossingFormPiece (path.lastPiece.applySymplectic S))
      (ia : Algebraic.FullMatrixInventory A hA) (ib : Algebraic.FullMatrixInventory B hB) :
      ∃ y, (path.lastPiece.start ≤ y ∧ y ≤ path.lastPiece.stop) ∧
        (ib.leave : Int) - ia.leave = comparisonOffset path.lastPiece hc y := by
    subst A
    subst B
    exact leave_offset path.lastPiece hc ia ib
  have endEq : (crossingFormChain (path.applySymplectic S)).lastPiece =
      crossingFormPiece (path.lastPiece.applySymplectic S) := by
    rw [crossingFormChain_lastPiece, LagrangianPath.applySymplectic_lastPiece]
  obtain ⟨y, hy, last⟩ := last_read (crossingFormChain_lastPiece path) endEq a.last b.last
  have same := path_offset hc path clear
    (fun r m => after _ (Purelib.Data.List.Map.mem_map.mpr ⟨r, m, rfl⟩)) hx hy
  change b.jumps = a.jumps
  rw [b.total, a.total]
  omega0

end Purelib.LinearAlgebra.SpectralFlow.Maslov
