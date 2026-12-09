module

public import Purelib.RootIsolation.Sturm.Cut.Basic
import Purelib.RootIsolation.Sturm.Count.Interior
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Bounds
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Polynomial.Dense.Rational.Squarefree.Decomposition
import Purelib.Polynomial.Dense.Rational.Bezout.Evaluation
import Purelib.Polynomial.Dense.Derivative.Map
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Data.List.Fold
import Purelib.Data.Rat.List.Maximum.Attainment
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega

/-! Degree bounds for polynomial roots represented by disjoint rational cuts. -/

public section

namespace Purelib.RootIsolation.Sturm

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Count.Basic (sturmRootCount2 sturmRootCount2_add)

namespace Count

/-- The doubled distinct-root count is at most twice the polynomial degree.

The signed chain starts with the gcd-reduced derivative, whose coefficient
count is at most the degree of the original polynomial. -/
theorem le_twice_degree {p : CoordinatePolynomial} (nz : p.isZero = false) (a b : Rational) :
    sturmRootCount2 p a b ≤ (p.natDegree : Int) + p.natDegree := by
  let d := Derivative.derivative p
  let g := GCD.gcd d p
  let f := GCD.leftFactor d p
  have upper := (Bounds.cauchyIndex2_bounds f (GCD.rightFactor d p) a b).2
  change sturmRootCount2 p a b ≤ _ at upper
  have bound : f.degreeCount ≤ p.natDegree := by
    cases zero : f.isZero with
    | true => rw [DensePolynomial.degreeCount_eq_zero_of_isZero zero]; exact Nat.zero_le _
    | false =>
      have gn : g.isZero = false := (GCD.extendedGCD d p).nonzero (.inr nz)
      have prod := DensePolynomial.isZero_mul_eq_false gn zero
      have eq : d.normalize = g * f :=
        Purelib.Polynomial.Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq
          (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_mul _ _) (fun x => by
            rw [DensePolynomial.eval_normalize, DensePolynomial.eval_mul]
            exact GCD.leftFactor_eval_identity d p x)
      have count := congrArg (fun q : CoordinatePolynomial => q.degreeCount) eq
      rw [DensePolynomial.degreeCount_normalize, ← DensePolynomial.natDegree_add_one_eq_degreeCount prod,
        DensePolynomial.natDegree_mul gn zero] at count
      have deriv := Derivative.derivative_degreeCount_add_one_le nz
      change d.degreeCount + 1 ≤ _ at deriv
      rw [← DensePolynomial.natDegree_add_one_eq_degreeCount nz] at deriv
      rw [← DensePolynomial.natDegree_add_one_eq_degreeCount zero]
      omega0
  omega0

end Count

namespace Cut

/-- Count the isolated roots at which the given rational polynomial vanishes. -/
def hits (p : CoordinatePolynomial) (cs : List SingletonCut) : Nat :=
  (cs.map fun c => if c.evalSign p = .zero then 1 else 0).sum

/-- Counts on the intervening regular gaps bound the number of selected roots by the enclosing Sturm count. -/
theorem twice_hits_le {p : CoordinatePolynomial} (cs : List SingletonCut) {a b : Rational}
    (ab : a ≤ b) (lo : p.eval a ≠ 0) (hi : p.eval b ≠ 0)
    (fits : ∀ c ∈ cs, a ≤ c.cell.interval.lower ∧ c.cell.interval.upper ≤ b)
    (clear : ∀ c ∈ cs, p.eval c.cell.interval.lower ≠ 0 ∧ p.eval c.cell.interval.upper ≠ 0)
    (ordered : cs.Pairwise fun c t => c.cell.interval.upper ≤ t.cell.interval.lower) :
    (hits p cs : Int) + hits p cs ≤ sturmRootCount2 p a b := by
  induction cs generalizing a with
  | nil => exact Count.nonneg_of_regular ab lo hi
  | cons c cs ih =>
    have before := fits c (.head _)
    have reg := clear c (.head _)
    have sep := List.pairwise_cons.mp ordered
    have tail := ih before.2 reg.2 (fun t m => ⟨sep.1 t m, (fits t (.tail _ m)).2⟩)
      (fun t m => clear t (.tail _ m)) sep.2
    have gap := Count.nonneg_of_regular before.1 lo reg.1
    rw [sturmRootCount2_add p a c.cell.interval.lower b,
      sturmRootCount2_add p c.cell.interval.lower c.cell.interval.upper b]
    change (((if c.evalSign p = .zero then 1 else 0) + hits p cs : Nat) : Int) + _ ≤ _
    by_cases zero : c.evalSign p = .zero
    · obtain ⟨r⟩ := c.inhabited
      have root := r.of_equation ((c.evalSign_eq_zero_iff p r).mp zero)
      have pos := (Count.positive_iff_root c.cell reg.1 reg.2).mpr ⟨root⟩
      obtain ⟨n, count, _⟩ := Count.count_and_sign c.cell.proper.le reg.1 reg.2
      change 0 < sturmRootCount2 p _ _ at pos
      change ((if c.evalSign p = .zero then 1 else 0) + hits p cs : Nat) +
        (((if c.evalSign p = .zero then 1 else 0) + hits p cs : Nat) : Int) ≤ _
      rw [ite_eq_left zero]
      omega0
    · have nonneg := Count.nonneg_of_regular c.cell.proper.le reg.1 reg.2
      change ((if c.evalSign p = .zero then 1 else 0) + hits p cs : Nat) +
        (((if c.evalSign p = .zero then 1 else 0) + hits p cs : Nat) : Int) ≤ _
      rw [ite_eq_right zero]
      omega0

open Purelib.Algebra.Galois
open Purelib.Polynomial.Dense.Rational.Squarefree

private def weight (c : SingletonCut) (fs : List Factor) : Nat :=
  (fs.map fun f => if c.evalSign f.polynomial = .zero then 1 else 0).sum

private theorem product_order (c : SingletonCut) (r : c.Root) (fs : List Factor) :
    HasRootOrder (Map.map r.embedding.ringMap.toFun (factorProduct fs)) r.point (weight c fs) := by
  let φ := r.embedding.ringMap
  induction fs with
  | nil =>
    apply HasRootOrder.of_ne_zero
    change evalPolyRing φ (DensePolynomial.constant 1) r.point ≠ 0
    rw [evalPolyRing_constant, φ.map_one]
    exact r.order.pos_ne_zero r.order.pos_one
  | cons f fs ih =>
    change HasRootOrder (Map.map φ.toFun (f.polynomial * factorProduct fs)) r.point
      ((if c.evalSign f.polynomial = .zero then 1 else 0) + weight c fs)
    rw [Map.map_mul φ.toFun φ.map_zero r.embedding_injective φ.map_add φ.map_mul]
    apply HasRootOrder.mul _ ih
    by_cases zero : c.evalSign f.polynomial = .zero
    · rw [ite_eq_left zero]
      have root := (c.evalSign_eq_zero_iff _ r).mp zero
      apply HasRootOrder.of_simple r.order.charZero root
      change (Derivative.derivative (Map.map φ.toFun f.polynomial)).eval r.point ≠ 0
      rw [← Derivative.Map.map_derivative φ.toFun φ.map_zero r.embedding_injective φ.map_add f.polynomial]
      exact f.squarefree.evalPolyRing_ne_zero φ (r.order.pos_ne_zero r.order.pos_one) root
    · rw [ite_eq_right zero]
      exact HasRootOrder.of_ne_zero (fun collapse => zero ((c.evalSign_eq_zero_iff _ r).mpr collapse))

private theorem sum_weights {a b : Rational} (cs : List SingletonCut) (fs : List Factor)
    (ab : a ≤ b) (fits : ∀ c ∈ cs, a ≤ c.cell.interval.lower ∧ c.cell.interval.upper ≤ b)
    (ordered : cs.Pairwise fun c t => c.cell.interval.upper ≤ t.cell.interval.lower)
    (regular : ∀ f ∈ fs, f.polynomial.eval a ≠ 0 ∧ f.polynomial.eval b ≠ 0 ∧
      ∀ c ∈ cs, f.polynomial.eval c.cell.interval.lower ≠ 0 ∧ f.polynomial.eval c.cell.interval.upper ≠ 0) :
    (cs.map (fun c => weight c fs)).sum ≤ (fs.map fun f => f.polynomial.natDegree).sum := by
  induction fs with
  | nil => exact (Purelib.Data.List.Fold.foldr_add_map_zero cs).le
  | cons f fs ih =>
    obtain ⟨lo, hi, clear⟩ := regular f (.head _)
    have count := twice_hits_le cs ab lo hi fits clear ordered
    have bound := Count.le_twice_degree f.nonzero a b
    have head : hits f.polynomial cs ≤ f.polynomial.natDegree := by omega0
    have tail := ih (fun t m => regular t (.tail _ m))
    have split (xs : List SingletonCut) :
        (xs.map (fun c => weight c (f :: fs))).sum = hits f.polynomial xs + (xs.map (fun c => weight c fs)).sum :=
      Purelib.Data.List.Fold.foldr_add_map_pointwise_add xs
        (fun c => if c.evalSign f.polynomial = .zero then 1 else 0) (fun c => weight c fs)
    rw [split]
    exact Nat.add_le_add head tail

/-- The exact multiplicities of any ordered disjoint family of singleton cuts
of one polynomial sum to at most its degree. Each squarefree occurrence pays
once for each of its selected roots, even when different cuts use different fields. -/
theorem sum_multiplicity_le_degree {p : CoordinatePolynomial} (cs : List SingletonCut)
    (defines : ∀ c ∈ cs, c.poly = p)
    (ordered : cs.Pairwise fun c t => c.cell.interval.upper ≤ t.cell.interval.lower) :
    (cs.map SingletonCut.multiplicity).sum ≤ p.natDegree := by
  cases cs with
  | nil => exact Nat.zero_le _
  | cons first rest =>
    let cs := first :: rest
    obtain ⟨w⟩ := first.inhabited
    have m := first.multiplicity_spec w
    have eq := defines first (.head _)
    have positive : 0 < p.natDegree := eq ▸ m.1.trans_le m.2.1
    obtain ⟨last, member, lastBound⟩ := Purelib.Data.Rat.List.Maximum.exists_maximizer
      (fun c : SingletonCut => c.cell.interval.upper) (first :: rest) (List.cons_ne_nil _ _)
    have lo : p.eval first.cell.interval.lower ≠ 0 := eq ▸ first.lowerClear
    have hi : p.eval last.cell.interval.upper ≠ 0 := defines last member ▸ last.upperClear
    have firstBound (c : SingletonCut) (m : c ∈ cs) : first.cell.interval.lower ≤ c.cell.interval.lower := by
      rcases Purelib.Data.List.Membership.mem_cons.mp m with rfl | t
      · exact le_rfl
      · exact first.cell.proper.le.trans ((List.pairwise_cons.mp ordered).1 c t)
    let d := decompose p (DensePolynomial.isZero_false_of_eval_ne lo) positive
    have identity (x : Rational) : p.eval x = (factorProduct d.factors).eval x :=
      (DensePolynomial.eval_normalize _ _).symm.trans (d.evalIdentity x)
    have reg {x : Rational} (h : p.eval x ≠ 0) (f : Factor) (m : f ∈ d.factors) : f.polynomial.eval x ≠ 0 :=
      fun z => h ((DensePolynomial.eval_normalize _ _).symm.trans ((d.eval_eq_zero_iff x).mpr ⟨f, m, z⟩))
    have upper := sum_weights cs d.factors (first.cell.proper.le.trans (lastBound first (.head _)))
      (fun c m => ⟨firstBound c m, lastBound c m⟩) ordered (fun f fm =>
      ⟨reg lo f fm, reg hi f fm, fun c cm =>
        ⟨reg (defines c cm ▸ c.lowerClear) f fm, reg (defines c cm ▸ c.upperClear) f fm⟩⟩)
    have read (c : SingletonCut) (cm : c ∈ cs) : c.multiplicity = weight c d.factors := by
      obtain ⟨r⟩ := c.inhabited
      obtain ⟨q, clear, product⟩ := product_order c r d.factors
      apply (c.multiplicity_spec r).2.2.unique r.order.charZero
      refine ⟨q, clear, fun x => ?_⟩
      have transported := evalPolyRing_eval_congr charZero_rational r.embedding.ringMap x identity
      change evalPolyRing r.embedding.ringMap c.poly x = _
      exact (congrArg (fun v => evalPolyRing r.embedding.ringMap v x) (defines c cm)).trans
        (transported.trans (product x))
    rw [show List.map SingletonCut.multiplicity cs = _ from Purelib.Data.List.Map.map_congr_left read]
    exact upper.trans_eq (d.degreeSum.trans (DensePolynomial.natDegree_normalize p))

end Cut

end Purelib.RootIsolation.Sturm

end
