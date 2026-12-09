module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh
import Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh.Peeling
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic.Monotone
import Purelib.LinearAlgebra.SpectralFlow.Crossings.AlgebraicCompleteness
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.RootIsolation.Sturm.Count.Comparison
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.QuotientFreeOmega

/-! Exact distinct determinant root counts for the crossing lists returned by the Sturm mesh. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh

open Purelib.Algebra.Galois
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_eq_zero)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Gaussian.Conjugation (rationalNormPolynomial eval_rationalNormPolynomial)
open Gaussian.Components (realPart eval_realPart)
open Purelib.RootIsolation.Sturm.Count
open Purelib.RootIsolation.Sturm.Count.Basic (sturmRootCount2 sturmRootCount2_refl sturmRootCount2_add cellCount2)
open Crossings

private theorem factor_square {q : Poly} (real : IsRealPoly q) (t : Fraction.Rational) :
    (rationalNormPolynomial q).eval t = (realPart q).eval t * (realPart q).eval t := by
  rw [eval_rationalNormPolynomial, eval_realPart, Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
  change _ * _ + (q.eval ⟨t, 0⟩).im * _ = _
  rw [real.eval_im_zero, zero_mul, add_zero]
  rfl

private theorem event_factor_count {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p} (e : IsolatedCrossing p h) :
    ∃ c : Interval.Proper.Cell, c.interval.lower = e.lower ∧ c.interval.upper = e.upper ∧
      (rationalNormPolynomial e.factor).eval e.lower ≠ 0 ∧ (rationalNormPolynomial e.factor).eval e.upper ≠ 0 ∧
      cellCount2 (rationalNormPolynomial e.factor) c = 2 := by
  let q := realPart e.factor
  have reading (t : Fraction.Rational) : q.eval t = (e.factor.eval ⟨t, 0⟩).re := eval_realPart _ _
  have ready (neq : q.eval e.lower ≠ q.eval e.upper) (lo : q.eval e.lower ≠ 0) (hi : q.eval e.upper ≠ 0)
      (run : ∀ c : Interval.Proper.Cell, c.interval.lower = e.lower → c.interval.upper = e.upper → cellCount2 q c = 2) :
      ∃ c : Interval.Proper.Cell, c.interval.lower = e.lower ∧ c.interval.upper = e.upper ∧
        (rationalNormPolynomial e.factor).eval e.lower ≠ 0 ∧ (rationalNormPolynomial e.factor).eval e.upper ≠ 0 ∧
        cellCount2 (rationalNormPolynomial e.factor) c = 2 := by
    have proper := lt_of_le_of_ne e.ordered (fun z => neq (congrArg q.eval z))
    let c : Interval.Proper.Cell := ⟨⟨e.lower, e.upper, e.ordered⟩, proper⟩
    have nz {x} (reg : q.eval x ≠ 0) : (rationalNormPolynomial e.factor).eval x ≠ 0 := by
      rw [factor_square e.factorReal]
      exact ExplicitField.mul_ne_zero reg reg
    exact ⟨c, rfl, rfl, nz lo, nz hi, (count_eq_of_eval_square (factor_square e.factorReal) c lo hi).symm.trans
      (run c rfl rfl)⟩
  have signs := e.factorSigns
  have derivative := e.factorMonotone
  cases dir : e.factorRising with
  | true =>
    rw [dir, ite_eq_left rfl] at signs derivative
    rw [← reading, ← reading] at signs
    apply ready (signs.1.trans signs.2).ne signs.1.ne signs.2.ne'
    intro c l u
    apply Scalar.count_two_of_nondecreasing c (l ▸ signs.1) (u ▸ signs.2)
    intro x y hx hy le
    unfold Interval.Bounds.Contains at hx hy
    rw [l, u] at hx hy
    by_cases eq : x = y
    · rw [eq]
    · have lt := lt_of_le_of_ne le eq
      exact (reading x).trans_le ((strictMono_of_realPolyPos_derivative e.ordered derivative hx hy lt).le.trans_eq
        (reading y).symm)
  | false =>
    rw [dir, ite_eq_right (by decide : ¬false = true)] at signs derivative
    rw [← reading, ← reading] at signs
    apply ready (signs.2.trans signs.1).ne' signs.1.ne' signs.2.ne
    intro c l u
    apply Scalar.count_two_of_nonincreasing c (l ▸ signs.1) (u ▸ signs.2)
    intro x y hx hy le
    unfold Interval.Bounds.Contains at hx hy
    rw [l, u] at hx hy
    by_cases eq : x = y
    · rw [eq]
    · have lt := lt_of_le_of_ne le eq
      exact (reading y).trans_le ((strictAnti_of_realPolyPos_neg_derivative e.ordered derivative hx hy lt).le.trans_eq
        (reading x).symm)

/-- A crossing cell whose seed is an actual determinant factor contains precisely one distinct singular parameter. -/
theorem count_of_crossing {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p} (e : IsolatedCrossing p h)
    (seed : e.factor ∈ extractRealSquarefreeFactors p.determinant) :
    sturmRootCount2 (realEventPolynomial p) e.lower e.upper = 2 := by
  obtain ⟨c, l, u, lo, hi, count⟩ := event_factor_count e
  obtain ⟨g, divides⟩ := factor_of_mem_extractRealSquarefreeFactors seed
  let f := rationalNormPolynomial e.factor
  let d := realEventPolynomial p
  have fact (x : Fraction.Rational) : d.eval x = (f * rationalNormPolynomial g).eval x := by
    rw [DensePolynomial.eval_mul, realEventPolynomial_eval, ← p.eval_determinant, divides, normSq_mul,
      show f.eval x = _ from eval_rationalNormPolynomial _ x, eval_rationalNormPolynomial g x]
  have ql : f.eval c.interval.lower ≠ 0 := l ▸ lo
  have qu : f.eval c.interval.upper ≠ 0 := u ▸ hi
  have countEq := count_eq_of_roots_iff (q := d) c ql qu (fun x hx => by
    constructor
    · intro clear z
      have singular := (realEventPolynomial_zero p x).mp z
      have root := e.model.factor_zero_of_det_zero x ⟨l ▸ hx.1, u ▸ hx.2⟩ singular
      exact clear ((eval_rationalNormPolynomial _ x).trans (normSq_eq_zero.mpr root))
    · intro clear z
      exact clear ((fact x).trans ((DensePolynomial.eval_mul _ _ x).trans (by rw [z, zero_mul]))))
    (fun cut fits => by
      constructor
      · rintro ⟨r⟩
        apply Nonempty.intro (r.of_equation (q := d) ?_)
        change evalPolyRing r.embedding.ringMap d r.point = 0
        rw [evalPolyRing_eval_congr charZero_rational r.embedding.ringMap r.point fact,
          evalPolyRing_mul charZero_rational,
          show evalPolyRing r.embedding.ringMap f r.point = 0 from r.is_root, zero_mul]
      · rintro ⟨r⟩
        by_cases z : evalPolyRing r.embedding.ringMap f r.point = 0
        · exact ⟨r.of_equation z⟩
        · have dn := DensePolynomial.isZero_false_of_eval_ne (show d.eval c.interval.lower ≠ 0 from fun v =>
            ql ((eval_rationalNormPolynomial _ _).trans (normSq_eq_zero.mpr (e.model.factor_zero_of_det_zero _
              ⟨l ▸ le_rfl, u ▸ c.proper.le⟩ ((realEventPolynomial_zero _ _).mp v)))))
          exact (e.model.regular_at_root dn r ⟨l ▸ fits.1, u ▸ fits.2⟩ z r.is_root).elim)
  change sturmRootCount2 d e.lower e.upper = 2
  rw [← l, ← u]
  exact countEq.symm.trans count

private theorem count_of_clear {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    {l u : Fraction.Rational} {le : l ≤ u} (cert : IntervalClearance p h l u le) :
    sturmRootCount2 (realEventPolynomial p) l u = 0 := by
  by_cases eq : l = u
  · rw [eq, sturmRootCount2_refl]
  · have lt := lt_of_le_of_ne le eq
    let c : Interval.Proper.Cell := ⟨⟨l, u, le⟩, lt⟩
    have clear {t : Fraction.Rational} (inside : l ≤ t ∧ t ≤ u) : (realEventPolynomial p).eval t ≠ 0 :=
      fun z => cert.determinant_ne_zero_at t inside ((realEventPolynomial_zero _ _).mp z)
    have lc := clear ⟨le_rfl, le⟩
    apply (zero_iff_no_root c lc (clear ⟨le, le_rfl⟩)).mpr
    rintro ⟨r⟩
    exact cert.determinant_regular_at_root ⟨le_rfl, le_rfl⟩ (DensePolynomial.isZero_false_of_eval_ne lc) r r.is_root

/-- Counting the actual crossing cells of a certified segment gives half its doubled determinant Sturm count
when every crossing seed comes from the determinant. -/
theorem count_of_segment {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p} {l u : Fraction.Rational} {le : l ≤ u}
    (seg : IsolatedSegment p h l u le)
    (seeds : ∀ e ∈ seg.events, e.factor ∈ extractRealSquarefreeFactors p.determinant) :
    sturmRootCount2 (realEventPolynomial p) l u = (seg.events.length : Int) + seg.events.length := by
  induction seg with
  | clear _ cert => exact count_of_clear cert
  | crossing _ e a b =>
    exact a ▸ b ▸ count_of_crossing e (seeds e (.head _))
  | @append l m u _ lm mu s t ihs iht =>
    have left := ihs (fun e mem => seeds e (List.mem_append_left _ mem))
    have right := iht (fun e mem => seeds e (List.mem_append_right _ mem))
    change _ = (((s.events ++ t.events).length : Nat) : Int) + (s.events ++ t.events).length
    rw [sturmRootCount2_add _ l m u, left, right, List.length_append, Int.natCast_add]
    omega0

/-- The doubled determinant Sturm count is exactly twice the returned mesh segment's event-list length. -/
theorem segmentOn_eventCount {n budget : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    (w : IsolatedPieceWitness budget p h) (c : Interval.Proper.Cell) (lo : p.start ≤ c.interval.lower)
    (hi : c.interval.upper ≤ p.stop)
    (lc : Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant n (p.eval c.interval.lower) ≠ 0)
    (uc : Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant n (p.eval c.interval.upper) ≠ 0) :
    let seg := segmentOn w c lo hi lc uc
    cellCount2 (realEventPolynomial p) c = (seg.events.length : Int) + seg.events.length :=
  count_of_segment _ (fun _ mem => segmentOn_factor_mem w c lo hi lc uc mem)

end Purelib.LinearAlgebra.SpectralFlow.Clusters.SturmMesh

end
