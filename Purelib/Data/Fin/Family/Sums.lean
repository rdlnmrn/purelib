module

public import Purelib.Data.Fin.Family
import Purelib.Data.Nat.Division.Bounds
import Purelib.Tactic.QuotientFreeOmega

/-!
# Reflected totals of consecutive finite families

The original total keeps the same family sizes in their original order.
A last-entry readback and a reflection pairing evaluate its double
without constructing a second family or changing its consecutive indices.
-/

namespace Purelib.Data.Fin.Family

open Purelib.Data.Nat

/-- Appending one displayed family adds its last original size to the same prefix total. -/
private theorem total_succ_last (count : Nat) (sizes : Nat → Nat) :
    total (count + 1) sizes = total count sizes + sizes count := by
  induction count generalizing sizes with
  | zero =>
      change sizes 0 + 0 = 0 + sizes 0
      exact (Nat.add_zero _).trans (Nat.zero_add _).symm
  | succ count inductionHypothesis =>
      change sizes 0 + total (count + 1) (fun index => sizes (index + 1)) =
        (sizes 0 + total count (fun index => sizes (index + 1))) + sizes (count + 1)
      rewrite [inductionHypothesis]
      exact (Nat.add_assoc _ _ _).symm

/-- Pointwise equality on the original bounded family preserves its total. -/
public theorem total_congr : ∀ (count : Nat) (first second : Nat → Nat),
    (∀ index, index < count → first index = second index) → total count first = total count second
  | 0, _first, _second, _same => rfl
  | count + 1, first, second, same => by
      exact congrArg₂ (· + ·) (same 0 (Nat.zero_lt_succ count))
        (total_congr count (fun index => first (index + 1)) (fun index => second (index + 1))
          (fun index below => same (index + 1) (Nat.succ_lt_succ below)))

/-- Addition at each original family splits its total into the two same ordered totals. -/
private theorem total_add : ∀ (count : Nat) (first second : Nat → Nat),
    total count (fun index => first index + second index) = total count first + total count second
  | 0, _first, _second => rfl
  | count + 1, first, second => by
      change first 0 + second 0 + total count (fun index => first (index + 1) + second (index + 1)) =
        (first 0 + total count (fun index => first (index + 1))) +
          (second 0 + total count (fun index => second (index + 1)))
      rewrite [total_add count (fun index => first (index + 1)) (fun index => second (index + 1))]
      omega0

/-- A constant original family has its count times that same size as total. -/
public theorem total_const (count value : Nat) : total count (fun _ => value) = count * value := by
  induction count with
  | zero => exact (Nat.zero_mul value).symm
  | succ count inductionHypothesis =>
      change value + total count (fun _ => value) = (count + 1) * value
      rewrite [inductionHypothesis, Nat.succ_mul]
      exact Nat.add_comm _ _

/-- Original equal-width family encoding keeps the same row-major natural coordinate. -/
public theorem encode_const (width : Nat) : ∀ rows (row : Fin rows) (child : Fin width),
    (encode rows (fun _ => width) ⟨row, child⟩).val = width * row.val + child.val
  | 0, row, _ => Fin.elim0 row
  | rows + 1, row, child => by
      refine Fin.cases_induction
        (motive := fun row : Fin (rows + 1) => ∀ child : Fin width,
          (encode (rows + 1) (fun _ => width) ⟨row, child⟩).val =
            width * row.val + child.val) ?_ ?_ row child
      · intro child
        change child.val = width * 0 + child.val
        rewrite [Nat.mul_zero, Nat.zero_add]
        rfl
      · intro row child
        change width + (encode rows (fun _ => width) ⟨row, child⟩).val =
          width * (row.val + 1) + child.val
        exact (congrArg (Nat.add width) (encode_const width rows row child)).trans
          ((Nat.add_assoc _ _ _).symm.trans
            (congrArg (fun value => value + child.val)
              ((Nat.add_comm _ _).trans (Nat.mul_succ _ _).symm)))

/-- Reflection reverses the same bounded family without changing its total. -/
private theorem total_reflection : ∀ (count : Nat) (sizes : Nat → Nat),
    total count (fun index => sizes (count - 1 - index)) = total count sizes
  | 0, _sizes => rfl
  | count + 1, sizes => by
      change sizes count + total count (fun index => sizes (count - (index + 1))) = total (count + 1) sizes
      have middle := total_congr count
        (fun index => sizes (count - (index + 1))) (fun index => sizes (count - 1 - index))
        (fun index _below => congrArg sizes (by omega0))
      exact (congrArg (sizes count + ·) (middle.trans (total_reflection count sizes))).trans
        ((Nat.add_comm _ _).trans (total_succ_last count sizes).symm)

/-- Reflected pairs with displayed deficits count twice the original total plus those deficits.

Only scalar pointwise pair identities are used. The original family and
its original correction family are summed in their unchanged consecutive
order, so a central fixed index contributes its own correction once.
-/
public theorem twice_total_add_of_reflection (count : Nat) (sizes correction : Nat → Nat) (pairTotal : Nat)
    (paired : ∀ index, index < count →
      sizes index + sizes (count - 1 - index) + correction index = pairTotal) :
    2 * total count sizes + total count correction = count * pairTotal := by
  have pointwise := total_congr count
    (fun index => sizes index + sizes (count - 1 - index) + correction index)
    (fun _ => pairTotal) paired
  have expanded := total_add count (fun index => sizes index + sizes (count - 1 - index)) correction
  have pairs := total_add count sizes (fun index => sizes (count - 1 - index))
  have reflected := total_reflection count sizes
  have constant := total_const count pairTotal
  rewrite [Nat.two_mul]
  omega0

/-- The original quotient counts zero-remainder positive indices in their original prefix.

The last-entry recurrence visits each positive index exactly once. Its
indicator is precisely the increment of that same ordinary quotient.
-/
public theorem total_mod_zero (count : Nat) {divisor : Nat} (positive : 0 < divisor) :
    total count (fun index => if (index + 1) % divisor = 0 then 1 else 0) = count / divisor := by
  induction count with
  | zero => exact (Division.zero_div divisor).symm
  | succ count inductionHypothesis =>
      exact (total_succ_last count (fun index => if (index + 1) % divisor = 0 then 1 else 0)).trans
        ((congrArg (· + (if (count + 1) % divisor = 0 then 1 else 0)) inductionHypothesis).trans
          (Division.succ_div_eq count positive).symm)

/-- A constant sum on reflected family pairs evaluates twice the original total.

The exact reflected-total law sums the same scalar pair equalities.
The correction family is identically zero, including empty ranges and
a central fixed entry.
-/
public theorem twice_total_of_reflection : ∀ (count : Nat) (sizes : Nat → Nat) (pairTotal : Nat),
    (∀ index, index < count → sizes index + sizes (count - 1 - index) = pairTotal) →
      2 * total count sizes = count * pairTotal := by
  intro count sizes pairTotal paired
  have corrected := twice_total_add_of_reflection count sizes (fun _ => 0) pairTotal
    (fun index below => (Nat.add_zero _).trans (paired index below))
  have zeros := total_const count 0
  rewrite [zeros, Nat.mul_zero, Nat.add_zero] at corrected
  exact corrected

end Purelib.Data.Fin.Family
