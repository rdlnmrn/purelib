module

public import Purelib.RootIsolation.Sturm.Count.Basic
public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Index
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Residue
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Resolution
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Subdivision
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.SturmTarski
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Subdivision
import Purelib.Data.List.Filter
import Purelib.Data.Rat.Sign.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! Counting distinct interior events and transporting endpoint signs across an empty Sturm interval. -/

public section

namespace Purelib.RootIsolation.Sturm.Count

open Purelib.Algebra.Galois (RationalOrderedRoot)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Sign.Basic (sign sign_eq_of_mul_pos sign_of_neg sign_of_pos sign_zero)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open EventPartition (Subdivision)
open Purelib.RootIsolation.Sturm.Count.Basic (sturmRootCount2 cellCount2 sturmRootCount2_refl)

/-- A coefficient-derived upper bound on subdivision depth for isolating every distinct interior root. -/
def isolationDepth (p : CoordinatePolynomial) (nz : p.isZero = false) (cell : Interval.Proper.Cell) : Nat :=
  let numerator := Derivative.derivative p
  let squarefree := weightedDenominatorCoprime (derivative_eval_eq_unit_query p) nz
  let pole := poleWidth (Pair.Reduction.reducedPairCoprime numerator p) squarefree (poleRadius cell.interval)
  let event := EventPartition.Resolution.eventLeafWidth numerator p cell
  let width := min pole event
  Geometric.Depth.geometricDepth cell.interval.width (width / 2)

/-- Every leaf at `isolationDepth` or any finer depth meets both the pole separation and event resolution bounds. -/
theorem isolation_leaf_width {p : CoordinatePolynomial} (nz : p.isZero = false) (cell : Interval.Proper.Cell)
    {d : Nat} (later : isolationDepth p nz cell ≤ d)
    {c : Interval.Proper.Cell} (member : c ∈ (Subdivision.build (.constant 1) p nz d cell).leaves) :
    c.interval.width < poleWidth (Pair.Reduction.reducedPairCoprime (Derivative.derivative p) p)
      (weightedDenominatorCoprime (derivative_eval_eq_unit_query p) nz) (poleRadius cell.interval) ∧
    c.interval.width < EventPartition.Resolution.eventLeafWidth (Derivative.derivative p) p cell := by
  let d' := Derivative.derivative p
  let pole := poleWidth (Pair.Reduction.reducedPairCoprime d' p)
    (weightedDenominatorCoprime (derivative_eval_eq_unit_query p) nz) (poleRadius cell.interval)
  let event := EventPartition.Resolution.eventLeafWidth d' p cell
  have positive : 0 < min pole event := Fraction.Order.Basic.lt_min
    (poleWidth_pos _ _ (poleRadius_nonneg _)) (EventPartition.Resolution.eventLeafWidth_pos _ _ _)
  have small := EventPartition.Resolution.build_leaf_width_lt_of_depth_le (.constant 1) p nz cell positive later
    (leaf := c) member
  exact ⟨small.trans_le (Fraction.Order.Basic.min_le_left _ _), small.trans_le (Fraction.Order.Basic.min_le_right _ _)⟩

/-- At `isolationDepth` or any finer depth, each open leaf either excludes every algebraic root
or isolates one event with doubled Sturm count two. -/
theorem resolved {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0)
    {d : Nat} (later : isolationDepth p (Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne lo)
      cell ≤ d) :
    let nz := Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne lo
    ∀ c ∈ (Subdivision.build (.constant 1) p nz d cell).leaves,
      (cellCount2 p c = 0 ∧ ¬ Nonempty (RationalOrderedRoot p c.interval.lower c.interval.upper)) ∨
      (cellCount2 p c = 2 ∧ Nonempty (RationalOrderedRoot p c.interval.lower c.interval.upper)) := by
  intro nz
  let numerator := Derivative.derivative p
  let squarefree := weightedDenominatorCoprime (derivative_eval_eq_unit_query p) nz
  intro c member
  have refines := Subdivision.build_leaf_refines (.constant 1) p nz d cell member
  obtain ⟨smallPole, smallEvent⟩ := isolation_leaf_width nz cell later member
  let resolution := EventPartition.Resolution.resolveLeaf refines smallEvent
  have atRoot (root : RationalOrderedRoot p c.interval.lower c.interval.upper) : cellCount2 p c = 2 :=
    ordinary_at_root nz squarefree refines smallPole resolution root
  obtain ⟨lower, upper⟩ := query_leaf_clear nz d cell member lo hi
  by_cases zero : cellCount2 p c = 0
  · refine .inl ⟨zero, fun ⟨root⟩ => ?_⟩
    have impossible := zero.symm.trans (atRoot root)
    cases impossible
  · let poleRoot := rootOfNonzeroIndex resolution (Pair.Reduction.reducedDenominator_eval_ne_zero lower)
      (Pair.Reduction.reducedDenominator_eval_ne_zero upper) zero
    let root := poleRoot.of_equation (reducedDenominator_root poleRoot.embedding.ringMap poleRoot.is_root)
    exact .inr ⟨atRoot root, ⟨root⟩⟩

private theorem occupied_sum (p : CoordinatePolynomial) (cells : List Interval.Proper.Cell)
    (read : ∀ c ∈ cells, cellCount2 p c = 0 ∨ cellCount2 p c = 2) :
    let n := (cells.filter fun c => decide (cellCount2 p c = 2)).length
    (cells.map (cellCount2 p)).sum = (n : Int) + n := by
  induction cells with
  | nil => rfl
  | cons c cs ih =>
    have tail := ih (fun t h => read t (.tail _ h))
    dsimp only at tail ⊢
    rw [List.map_cons, List.sum_cons, Purelib.Data.List.Filter.filter_cons]
    rcases read c (.head _) with empty | full
    · rw [empty]
      change 0 + _ = _
      exact (Int.zero_add _).trans tail
    · rw [full]
      change 2 + _ = ((Nat.succ _ : Nat) : Int) + ((Nat.succ _ : Nat) : Int)
      rw [Int.natCast_succ, tail]
      omega0

/-- The doubled count reads the number of occupied leaves of one finite safe subdivision.
Every occupied leaf carries an ordered algebraic root and every empty leaf excludes one. -/
theorem isolating_census {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) :
    let nz := Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne lo
    ∃ d, let leaves := (Subdivision.build (.constant 1) p nz d cell).leaves
         let n := (leaves.filter fun c => decide (cellCount2 p c = 2)).length
         cellCount2 p cell = (n : Int) + n ∧ ∀ c ∈ leaves,
           (cellCount2 p c = 0 ∧ ¬ Nonempty (RationalOrderedRoot p c.interval.lower c.interval.upper)) ∨
           (cellCount2 p c = 2 ∧ Nonempty (RationalOrderedRoot p c.interval.lower c.interval.upper)) := by
  intro nz
  let d := isolationDepth p nz cell
  have read := resolved cell lo hi (Nat.le_refl _)
  refine ⟨d, ?_, read⟩
  exact (EventPartition.Index.build_cellIndex2_sum_for (Derivative.derivative p) p (.constant 1) p nz d cell).trans
    (occupied_sum p _ fun c m => (read c m).imp And.left And.left)

/-- A positive count between regular endpoints is equivalent to an actual root
in a finite ordered extension, including roots already rational. -/
theorem positive_iff_root {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) :
    0 < cellCount2 p cell ↔ Nonempty (RationalOrderedRoot p cell.interval.lower cell.interval.upper) := by
  let nz := Purelib.Polynomial.Dense.Basic.DensePolynomial.isZero_false_of_eval_ne lo
  obtain ⟨d, count, read⟩ := isolating_census cell lo hi
  let leaves := (Subdivision.build (.constant 1) p nz d cell).leaves
  let occupied := leaves.filter (fun c => decide (cellCount2 p c = 2))
  change cellCount2 p cell = (occupied.length : Int) + occupied.length at count
  constructor
  · intro positive
    cases eq : occupied with
    | nil =>
      rw [eq] at count
      change cellCount2 p cell = 0 at count
      exact False.elim (by omega0)
    | cons c cs =>
      have member : c ∈ occupied := eq ▸ List.Mem.head _
      obtain ⟨m, pair⟩ := Purelib.Data.List.Filter.mem_filter.mp member
      have full : cellCount2 p c = 2 := of_decide_eq_true pair
      rcases read c m with neutral | ⟨_, ⟨root⟩⟩
      · exact (False.elim (by omega0))
      · have fits := Subdivision.build_leaf_refines _ _ nz d cell m
        exact ⟨root.widen fits.1 fits.2⟩
  · rintro ⟨root⟩
    obtain ⟨c, m, witness⟩ := leaf_with_root nz d cell root
    rcases read c m with empty | full
    · exact (empty.2 ⟨{ root with above := witness.1, below := witness.2 }⟩).elim
    · have member : c ∈ occupied := Purelib.Data.List.Filter.mem_filter.mpr ⟨m, decide_eq_true full.1⟩
      have positive := List.length_pos_of_mem member
      omega0

private theorem same_sign_of_no_root {p : CoordinatePolynomial} {a b : Rational} (ordered : a ≤ b)
    (lo : p.eval a ≠ 0) (hi : p.eval b ≠ 0) (absent : ¬ Nonempty (RationalOrderedRoot p a b)) :
    sign (p.eval a) = sign (p.eval b) := by
  rcases lt_trichotomy (p.eval a * p.eval b) 0 with neg | zero | pos
  · exact (absent ⟨RationalOrderedRoot.of_crossing p ordered neg⟩).elim
  · exact (Fraction.Field.mul_ne_zero_direct lo hi zero).elim
  · exact sign_eq_of_mul_pos pos

/-- The distinct-root count between regular endpoints is nonnegative, even, and preserves
the endpoint signs whenever there are zero events. -/
theorem count_and_sign {p : CoordinatePolynomial} {a b : Rational} (ordered : a ≤ b)
    (lo : p.eval a ≠ 0) (hi : p.eval b ≠ 0) :
    ∃ n : Nat, sturmRootCount2 p a b = (n : Int) + n ∧ (n = 0 → sign (p.eval a) = sign (p.eval b)) := by
  by_cases proper : a < b
  · let cell : Interval.Proper.Cell := ⟨⟨a, b, ordered⟩, proper⟩
    obtain ⟨_, count, _⟩ := isolating_census cell lo hi
    refine ⟨_, count, fun empty => same_sign_of_no_root ordered lo hi (fun root => ?_)⟩
    have positive := (positive_iff_root cell lo hi).mpr root
    rw [empty] at count
    change cellCount2 p cell = 0 at count
    omega0
  · have eq := Fraction.Order.Basic.le_antisymm a b ordered (Fraction.Order.Arithmetic.le_of_not_gt_direct proper)
    subst b
    exact ⟨0, sturmRootCount2_refl _ _, fun _ => rfl⟩

/-- Zero count between regular endpoints excludes precisely the interior extension roots. -/
theorem zero_iff_no_root {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower ≠ 0) (hi : p.eval cell.interval.upper ≠ 0) :
    cellCount2 p cell = 0 ↔ ¬ Nonempty (RationalOrderedRoot p cell.interval.lower cell.interval.upper) := by
  have roots := positive_iff_root cell lo hi
  obtain ⟨n, count, _⟩ := count_and_sign cell.proper.le lo hi
  change cellCount2 p cell = _ at count
  constructor
  · intro zero root
    have positive := roots.mpr root
    omega0
  · intro absent
    by_cases zero : n = 0
    · rw [zero] at count
      exact count
    · exact (absent (roots.mp (by omega0))).elim

/-- The endpoint signs agree across any ordered interval of zero count with regular endpoints. -/
theorem sign_eq_of_count_zero {p : CoordinatePolynomial} {a b : Rational} (ordered : a ≤ b)
    (lo : p.eval a ≠ 0) (hi : p.eval b ≠ 0) (zero : sturmRootCount2 p a b = 0) :
    sign (p.eval a) = sign (p.eval b) := by
  obtain ⟨n, count, same⟩ := count_and_sign ordered lo hi
  exact same (by omega0)

/-- With regular endpoints and zero count, every rational point has the lower endpoint's sign. -/
theorem sign_at_of_count_zero {p : CoordinatePolynomial} (cell : Interval.Bounds)
    (left : p.eval cell.lower ≠ 0) (right : p.eval cell.upper ≠ 0) (zero : sturmRootCount2 p cell.lower cell.upper = 0)
    {x : Rational} (inside : cell.Contains x) : sign (p.eval cell.lower) = sign (p.eval x) := by
  by_cases atLower : x = cell.lower
  · exact atLower ▸ rfl
  by_cases atUpper : x = cell.upper
  · exact atUpper ▸ sign_eq_of_count_zero cell.valid left right zero
  have above := lt_of_le_of_ne inside.1 (Ne.symm atLower)
  have below := lt_of_le_of_ne inside.2 atUpper
  have absent := (zero_iff_no_root ⟨cell, above.trans below⟩ left right).mp zero
  have clear : p.eval x ≠ 0 := fun root => absent ⟨RationalOrderedRoot.of_rational p above below root⟩
  exact same_sign_of_no_root inside.1 left clear fun ⟨root⟩ => absent ⟨root.widen le_rfl inside.2⟩

/-- The doubled distinct-root count between regular endpoints is always nonnegative. -/
theorem nonneg_of_regular {p : CoordinatePolynomial} {a b : Rational} (ordered : a ≤ b)
    (lo : p.eval a ≠ 0) (hi : p.eval b ≠ 0) : 0 ≤ sturmRootCount2 p a b := by
  obtain ⟨n, count, _⟩ := count_and_sign ordered lo hi
  rw [count]
  omega0

/-- On an interval of zero Sturm count, clearance of either endpoint certifies both. -/
theorem endpoints_clear_of_count_zero {p : CoordinatePolynomial} (cell : Interval.Bounds)
    (zero : sturmRootCount2 p cell.lower cell.upper = 0)
    (clear : p.eval cell.lower ≠ 0 ∨ p.eval cell.upper ≠ 0) :
    p.eval cell.lower ≠ 0 ∧ p.eval cell.upper ≠ 0 :=
  RootSign.endpoints_of_even cell ⟨0, zero⟩ clear

/-- With regular endpoints and zero count, every rational point in the closed cell is regular. -/
theorem eval_ne_zero_of_count_zero {p : CoordinatePolynomial} (cell : Interval.Bounds)
    (left : p.eval cell.lower ≠ 0) (right : p.eval cell.upper ≠ 0) (zero : sturmRootCount2 p cell.lower cell.upper = 0)
    {x : Rational} (inside : cell.Contains x) : p.eval x ≠ 0 := by
  intro root
  have same := sign_at_of_count_zero cell left right zero inside
  rw [root, sign_zero] at same
  rcases lt_trichotomy (p.eval cell.lower) 0 with neg | z | pos
  · rw [sign_of_neg neg] at same; cases same
  · exact left z
  · rw [sign_of_pos pos] at same; cases same

end Purelib.RootIsolation.Sturm.Count

end
