module

public import Purelib.Data.Rat.Interval.Proper
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Index
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Subdivision
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery
public import Purelib.Algebra.Galois.OrderedExtension.RationalRoot
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Order
import Purelib.Data.List.Membership
import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Cut
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Reduced
import Purelib.Polynomial.Dense.Rational.SignedRemainder.SafeCut
import Purelib.Data.Rat.Fraction.Field

/-! Common finite subdivisions for the ordinary and weighted Sturm chains. -/

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex

open Dense.Basic (DensePolynomial)
open Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction

/-- The safe cut for the unit numerator retains a nonzero defining value. -/
public theorem query_cut_clear {defining : CoordinatePolynomial} (nonzero : defining.isZero = false)
    (cell : Interval.Proper.Cell) :
    defining.eval (EventPartition.Cut.safeSplit (DensePolynomial.constant 1) defining nonzero cell).cut ≠ 0 := by
  let unit : CoordinatePolynomial := DensePolynomial.constant 1
  let reduced := Pair.Reduction.reducedDenominator unit defining
  let point := (EventPartition.Cut.safeSplit unit defining nonzero cell).cut
  have coprime : Bezout.Basic.CoprimeCertificate defining unit := by
    refine ⟨0, unit, ?_⟩
    intro x
    rw [DensePolynomial.eval_zero, Field.zero_mul_direct, Field.zero_add,
      show unit.eval x = 1 from DensePolynomial.eval_constant _ _]
    exact (Field.mul_one_direct 1).symm
  have member : reduced ∈ SignedRemainder.Reduced.reducedChain unit defining := by
    obtain ⟨tail, chain⟩ := SignedRemainder.Basic.signedRemainderChain_eq_cons
      reduced (Pair.Reduction.reducedNumerator unit defining)
    change reduced ∈ SignedRemainder.Basic.Sturm.signedRemainderChain
      reduced (Pair.Reduction.reducedNumerator unit defining)
    rw [chain]
    exact .head tail
  have reducedClear : reduced.eval point ≠ 0 :=
    SignedRemainder.SafeCut.safeCut_avoids_chain unit defining nonzero cell.interval cell.proper member
  change defining.eval point ≠ 0
  rw [Dense.GCD.rightFactor_eval_identity unit defining point]
  exact Field.mul_ne_zero_direct (Pair.Reduction.gcd_eval_ne_zero_of_coprime coprime) reducedClear

open Purelib.Algebra.Galois (RationalOrderedRoot)
open EventPartition (Subdivision)

/-- A unit-guarded subdivision places the very same extension point strictly inside an original leaf. -/
public theorem leaf_with_root {p : CoordinatePolynomial} (nz : p.isZero = false) (d : Nat)
    (cell : Interval.Proper.Cell)
    (root : RationalOrderedRoot p cell.interval.lower cell.interval.upper) :
    ∃ c ∈ (Subdivision.build (.constant 1) p nz d cell).leaves,
      root.order.Lt (root.embedding.ringMap.toFun c.interval.lower) root.point ∧
        root.order.Lt root.point (root.embedding.ringMap.toFun c.interval.upper) := by
  induction d generalizing cell with
  | zero => exact ⟨cell, .head _, root.above, root.below⟩
  | succ d ih =>
    let cut := EventPartition.Cut.safeSplit (.constant 1) p nz cell
    rcases root.side_of_clear (query_cut_clear nz cell) with before | above
    · let next : RationalOrderedRoot p cut.leftCell.interval.lower cut.leftCell.interval.upper :=
        { root with below := before }
      obtain ⟨c, m, r⟩ := ih cut.leftCell next
      exact ⟨c, Purelib.Data.List.Membership.mem_append.mpr (.inl m), r⟩
    · let next : RationalOrderedRoot p cut.rightCell.interval.lower cut.rightCell.interval.upper :=
        { root with above := above }
      obtain ⟨c, m, r⟩ := ih cut.rightCell next
      exact ⟨c, Purelib.Data.List.Membership.mem_append.mpr (.inr m), r⟩

/-- Zero ordinary count forces zero weighted index on a list of resolved cells. -/
private theorem neutral_cell_sum {defining queried : CoordinatePolynomial} (cells : List Interval.Proper.Cell)
    {witness : Interval.Proper.Cell → RootSign → Prop}
    (resolved : ∀ cell ∈ cells,
      (EventPartition.Index.cellIndex2 (Dense.Derivative.derivative defining) defining cell = 0 ∧
        signQuery2 defining queried cell.interval = 0) ∨
      ∃ sign, RootSign.Certificate defining queried cell.interval sign ∧ witness cell sign) :
    let readCount := EventPartition.Index.cellIndex2 (Dense.Derivative.derivative defining) defining
    let readQuery (cell : Interval.Proper.Cell) := signQuery2 defining queried cell.interval
    0 ≤ (cells.map readCount).sum ∧ ((cells.map readCount).sum = 0 → (cells.map readQuery).sum = 0) := by
  induction cells with
  | nil => exact ⟨Int.le_refl 0, fun _ => rfl⟩
  | cons first rest ih =>
    let readCount := EventPartition.Index.cellIndex2 (Dense.Derivative.derivative defining) defining
    let readQuery (cell : Interval.Proper.Cell) := signQuery2 defining queried cell.interval
    change 0 ≤ readCount first + (rest.map readCount).sum ∧
      (readCount first + (rest.map readCount).sum = 0 → readQuery first + (rest.map readQuery).sum = 0)
    have tail := ih (fun cell member => resolved cell (List.Mem.tail _ member))
    rcases resolved first (.head _) with neutral | ⟨_, selected, _⟩
    · rw [show readCount first = 0 from neutral.1, show readQuery first = 0 from neutral.2,
        Data.Int.Arithmetic.zero_add, Data.Int.Arithmetic.zero_add]
      exact tail
    · rw [show readCount first = 2 from selected.isolates]
      have twoNonnegative : (0 : Int) ≤ 2 := Int.natCast_nonneg 2
      refine ⟨Data.Int.Order.add_nonneg twoNonnegative tail.1, fun zero => ?_⟩
      have twoZero := (Data.Int.Order.eq_zero_of_add_nonneg_eq_zero twoNonnegative tail.1 zero).1
      cases twoZero

/-- A count of two singles out one occurrence on a list of resolved cells.
The other occurrences have zero ordinary and weighted contributions. -/
private theorem singleton_cell_sum {defining queried : CoordinatePolynomial} (cells : List Interval.Proper.Cell)
    {witness : Interval.Proper.Cell → RootSign → Prop}
    (resolved : ∀ cell ∈ cells,
      (EventPartition.Index.cellIndex2 (Dense.Derivative.derivative defining) defining cell = 0 ∧
        signQuery2 defining queried cell.interval = 0) ∨
      ∃ sign, RootSign.Certificate defining queried cell.interval sign ∧ witness cell sign)
    (count : (cells.map (EventPartition.Index.cellIndex2 (Dense.Derivative.derivative defining) defining)).sum = 2) :
    ∃ cell ∈ cells, ∃ sign, witness cell sign ∧
      (cells.map (fun leaf => signQuery2 defining queried leaf.interval)).sum = sign.doubled := by
  induction cells with
  | nil =>
    exact False.elim (by cases count)
  | cons first rest ih =>
    let readCount := EventPartition.Index.cellIndex2 (Dense.Derivative.derivative defining) defining
    let readQuery (cell : Interval.Proper.Cell) := signQuery2 defining queried cell.interval
    have restResolved (cell) (member : cell ∈ rest) := resolved cell (List.Mem.tail _ member)
    change readCount first + (rest.map readCount).sum = 2 at count
    rcases resolved first (.head _) with neutral | ⟨sign, selected, retained⟩
    · rw [show readCount first = 0 from neutral.1, Data.Int.Arithmetic.zero_add] at count
      rcases ih restResolved count with ⟨cell, member, sign, retained, query⟩
      refine ⟨cell, .tail _ member, sign, retained, ?_⟩
      change readQuery first + (rest.map readQuery).sum = sign.doubled
      rw [show readQuery first = 0 from neutral.2, Data.Int.Arithmetic.zero_add]
      exact query
    · have same : (rest.map readCount).sum + 2 = 0 + 2 := by
        rw [Data.Int.Arithmetic.add_comm (rest.map readCount).sum 2, Data.Int.Arithmetic.zero_add]
        rw [show readCount first = 2 from selected.isolates] at count
        exact count
      have sumNeutral := (neutral_cell_sum rest restResolved).2 (Data.Int.Arithmetic.add_right_cancel same)
      refine ⟨first, .head _, sign, retained, ?_⟩
      change readQuery first + (rest.map readQuery).sum = sign.doubled
      rw [sumNeutral, Int.add_zero]
      exact selected.query_eq

/-- On a singleton subdivision the entire query equals that of any occupied leaf. -/
public theorem query_sum_at_member {p q : CoordinatePolynomial} (cells : List Interval.Proper.Cell)
    {witness : Interval.Proper.Cell → RootSign → Prop}
    (resolved : ∀ c ∈ cells,
      (EventPartition.Index.cellIndex2 (Dense.Derivative.derivative p) p c = 0 ∧ signQuery2 p q c.interval = 0) ∨
      ∃ s, RootSign.Certificate p q c.interval s ∧ witness c s)
    {c} (member : c ∈ cells) (full : EventPartition.Index.cellIndex2 (Dense.Derivative.derivative p) p c = 2) :
    let total := (cells.map (EventPartition.Index.cellIndex2 (Dense.Derivative.derivative p) p)).sum
    2 ≤ total ∧ (total = 2 → (cells.map (fun t => signQuery2 p q t.interval)).sum = signQuery2 p q c.interval) := by
  induction member with
  | head tail =>
    have rest := fun t (m : t ∈ tail) => resolved t (.tail _ m)
    obtain ⟨nonneg, neutral⟩ := neutral_cell_sum tail rest
    dsimp only
    rw [List.map_cons, List.sum_cons, full]
    exact ⟨by omega0, fun h => by rw [List.map_cons, List.sum_cons, neutral (by omega0), Int.add_zero]⟩
  | tail a m ih =>
    obtain ⟨lower, read⟩ := ih (fun t h => resolved t (.tail _ h))
    dsimp only at lower read ⊢
    rw [List.map_cons, List.sum_cons]
    rcases resolved a (.head _) with empty | ⟨_, cert, _⟩
    · rw [empty.1, Int.zero_add]
      exact ⟨lower, fun h => by rw [List.map_cons, List.sum_cons, empty.2, Int.zero_add, read h]⟩
    · rw [show EventPartition.Index.cellIndex2 (Dense.Derivative.derivative p) p a = 2 from cert.isolates]
      exact ⟨by omega0, fun h => False.elim (by omega0)⟩

public section

/-- Clearance of the original endpoints and every unit-guarded cut descends
to both endpoints of each actual leaf. -/
theorem query_leaf_clear {defining : CoordinatePolynomial} (nonzero : defining.isZero = false)
    (depth : Nat) (root : Interval.Proper.Cell) {leaf : Interval.Proper.Cell}
    (member : leaf ∈ (EventPartition.Subdivision.build (DensePolynomial.constant 1) defining nonzero depth root).leaves)
    (lowerClear : defining.eval root.interval.lower ≠ 0) (upperClear : defining.eval root.interval.upper ≠ 0) :
    defining.eval leaf.interval.lower ≠ 0 ∧ defining.eval leaf.interval.upper ≠ 0 := by
  induction depth generalizing root with
  | zero =>
    change leaf ∈ [root] at member
    cases Data.List.Membership.mem_singleton.mp member
    exact ⟨lowerClear, upperClear⟩
  | succ depth ih =>
    let unit : CoordinatePolynomial := DensePolynomial.constant 1
    let split := EventPartition.Cut.safeSplit unit defining nonzero root
    change leaf ∈
      (EventPartition.Subdivision.build unit defining nonzero depth split.leftCell).leaves ++
        (EventPartition.Subdivision.build unit defining nonzero depth split.rightCell).leaves at member
    have cutClear := query_cut_clear nonzero root
    rcases Data.List.Membership.mem_append.mp member with left | right
    · exact ih split.leftCell left lowerClear cutClear
    · exact ih split.rightCell right cutClear upperClear

namespace RootSign

/-- Transport the sign of the selected resolved cell to the original singleton cut.

Every leaf must certify either zero contribution to both indices or a local
singleton sign and its witness. Both index sums use the same ordered leaf
occurrences, and the selected leaf carries its original witness.
-/
theorem of_witnessed_subdivision
    {defining queried guardNumerator guardDenominator : CoordinatePolynomial}
    (guardNonzero : guardDenominator.isZero = false) (depth : Nat) (root : Interval.Proper.Cell)
    (isolates : EventPartition.Index.cellIndex2 (Dense.Derivative.derivative defining) defining root = 2)
    (lowerClear : defining.eval root.interval.lower ≠ 0)
    (upperClear : defining.eval root.interval.upper ≠ 0)
    {witness : Interval.Proper.Cell → RootSign → Prop}
    (resolved : ∀ leaf ∈
      (EventPartition.Subdivision.build guardNumerator guardDenominator guardNonzero depth root).leaves,
      (EventPartition.Index.cellIndex2 (Dense.Derivative.derivative defining) defining leaf = 0 ∧
        signQuery2 defining queried leaf.interval = 0) ∨
      ∃ sign, Certificate defining queried leaf.interval sign ∧ witness leaf sign) :
    ∃ leaf ∈ (EventPartition.Subdivision.build guardNumerator guardDenominator guardNonzero depth root).leaves,
      ∃ sign, witness leaf sign ∧ Certificate defining queried root.interval sign := by
  let leaves := (EventPartition.Subdivision.build guardNumerator guardDenominator guardNonzero depth root).leaves
  have count := EventPartition.Index.build_cellIndex2_sum_for (Dense.Derivative.derivative defining)
    defining guardNumerator guardDenominator guardNonzero depth root
  obtain ⟨leaf, member, sign, retained, query⟩ :=
    singleton_cell_sum leaves resolved (count.symm.trans isolates)
  have weighted := EventPartition.Index.build_cellIndex2_sum_for (signQueryNumerator defining queried)
    defining guardNumerator guardDenominator guardNonzero depth root
  exact ⟨leaf, member, sign, retained,
    Certificate.of_query isolates lowerClear upperClear (weighted.trans query)⟩

end RootSign

end

end Purelib.Polynomial.Dense.Rational.CauchyIndex
