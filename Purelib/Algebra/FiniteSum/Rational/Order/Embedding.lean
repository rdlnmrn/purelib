module

public import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Fin

/-! # Nonnegative rational sums over their original bounded subfamilies -/

namespace Purelib.Algebra.FiniteSum.Rational.Order

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_swap sumFin_ite_eq sumFin_zero sumFin_product)
open Purelib.Data.Fin.Product

/-- A nonnegative original finite sum bounds any injectively indexed subfamily.

Each original target receives the unique contribution of its preimage, or
zero if the finite source has no such index.
-/
public theorem sumFin_embedding_le {source target : Nat} (embed : Fin source → Fin target)
    (injective : ∀ {first last}, embed first = embed last → first = last)
    (values : Fin target → Rational) (nonnegative : ∀ index, 0 ≤ values index) :
    sumFin (fun index => values (embed index)) ≤ sumFin values := by
  let terms (i : Fin source) (j : Fin target) : Rational :=
    if j = embed i then values j else 0
  have each (j : Fin target) : sumFin (fun i => terms i j) ≤ values j := by
    let : Decidable (∃ i, embed i = j) := Data.Fin.existsDecidable source (fun i => embed i = j)
    by_cases present : ∃ i, embed i = j
    · obtain ⟨index, reached⟩ := present
      have singleton : sumFin (fun i => terms i j) = sumFin (fun i => if i = index then values j else 0) := by
        apply sumFin_congr
        intro i
        by_cases same : i = index
        · cases same
          exact (ite_eq_left reached.symm).trans (ite_eq_left rfl).symm
        · have different : j ≠ embed i := fun read => same (injective (read.symm.trans reached.symm))
          exact (ite_eq_right different).trans (ite_eq_right same).symm
      exact (singleton.trans (sumFin_ite_eq index (fun _ => values j))).le
    · have absent : sumFin (fun i => terms i j) = 0 :=
        (sumFin_congr (fun i => ite_eq_right (fun read => present ⟨i, read.symm⟩))).trans sumFin_zero
      exact absent.trans_le (nonnegative j)
  calc
    _ = sumFin (fun i => sumFin (terms i)) :=
      sumFin_congr (fun i => (sumFin_ite_eq (embed i) values).symm)
    _ = sumFin (fun j => sumFin (fun i => terms i j)) := sumFin_swap terms
    _ ≤ _ := IndexedBudget.sumFin_le each

/-- A nonnegative sum bounds its original injectively indexed blocks.

Both source positions are recovered from the original row-major code;
no separate list of the selected target entries is constructed.
-/
public theorem sumFin_product_embedding_le {rows width target : Nat} (positive : 0 < width)
    (embed : Fin rows → Fin width → Fin target)
    (injective : ∀ {first last left right}, embed first left = embed last right → first = last ∧ left = right)
    (values : Fin target → Rational) (nonnegative : ∀ index, 0 ≤ values index) :
    sumFin (fun row => sumFin (fun slot => values (embed row slot))) ≤ sumFin values := by
  let size := Nat.mul_comm rows width
  let position (index : Fin (rows * width)) := Fin.cast size index
  let selected (index : Fin (rows * width)) :=
    embed (Code.first positive (position index)) (Code.second positive (position index))
  have distinct {first last : Fin (rows * width)} (same : selected first = selected last) : first = last := by
    have reads := injective same
    apply Fin.ext
    have decoded := congrArg₂ Code.encode reads.1 reads.2
    exact congrArg (fun index : Fin (width * rows) => index.val)
      ((Code.encode_decode positive (position first)).symm.trans
        (decoded.trans (Code.encode_decode positive (position last))))
  have order (row : Fin rows) (slot : Fin width) :
      selected (Fin.mkDivMod row slot) = embed row slot := by
    have read : position (Fin.mkDivMod row slot) = Code.encode row slot := Fin.ext rfl
    exact congrArg₂ embed ((congrArg (Code.first positive) read).trans (Code.first_encode positive row slot))
      ((congrArg (Code.second positive) read).trans (Code.second_encode positive row slot))
  have all := sumFin_product rows width (fun index => values (selected index))
  have picks : sumFin (fun row => sumFin (fun slot => values (embed row slot))) =
      sumFin (fun index => values (selected index)) :=
    (sumFin_congr (fun row => sumFin_congr (fun slot => congrArg values (order row slot).symm))).trans all.symm
  exact picks.trans_le (sumFin_embedding_le selected distinct values nonnegative)

end Purelib.Algebra.FiniteSum.Rational.Order
