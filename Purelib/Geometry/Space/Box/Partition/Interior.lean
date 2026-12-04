module

public import Purelib.Geometry.Space.Box.Partition
import Purelib.Data.List.Pairwise

/-! # Original ownership of points strictly inside a partition leaf -/

namespace Purelib.Geometry.Space.Box

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- A strict interior point of a refined box is strictly inside its original enclosing box. -/
public theorem Refines.strictContains {inner outer : Box} (refinement : inner.Refines outer)
    {point : Fin 3 → Rational} (inside : inner.StrictContains point) : outer.StrictContains point :=
  fun axis => ⟨(refinement axis).1.trans_lt (inside axis).1, (inside axis).2.trans_le (refinement axis).2⟩

namespace Partition

variable {box : Box}

/-- An interior point of a leaf cannot belong even to the closed box of a different leaf. -/
private theorem interior_closed_pairwise (partition : Partition box) :
    partition.leaves.Pairwise (fun first last => ∀ point : Fin 3 → Rational,
      (first.StrictContains point → last.Contains point → False) ∧
      (first.Contains point → last.StrictContains point → False)) := by
  induction partition with
  | leaf parent => exact List.Pairwise.pairwise_singleton _ parent
  | split cut below above belowIH aboveIH =>
    apply List.Pairwise.pairwise_append belowIH aboveIH
    intro first firstMember last lastMember point
    have belowBound := (below.leaf_refines firstMember cut.direction).2
    have aboveBound := (above.leaf_refines lastMember cut.direction).1
    rw [cut.below_upper] at belowBound
    rw [cut.above_lower] at aboveBound
    exact ⟨fun a b => not_lt_of_ge (aboveBound.trans (b cut.direction).1) ((a cut.direction).2.trans_le belowBound),
      fun a b => not_lt_of_ge ((a cut.direction).2.trans belowBound) (aboveBound.trans_lt (b cut.direction).1)⟩

/-- Strict containment singles out one original index, including against closed neighbouring leaves. -/
public theorem index_eq_of_strict_and_closed (partition : Partition box)
    {first last : Fin partition.leaves.length} {point : Fin 3 → Rational}
    (firstIn : (partition.leaves.get first).StrictContains point)
    (lastIn : (partition.leaves.get last).Contains point) : first = last := by
  have separated := partition.interior_closed_pairwise
  rcases Nat.lt_trichotomy first.val last.val with forward | equal | backward
  · exact False.elim ((separated.pairwise_getElem first.val last.val first.isLt last.isLt forward point).1
      firstIn lastIn)
  · exact Fin.ext equal
  · exact False.elim ((separated.pairwise_getElem last.val first.val last.isLt first.isLt backward point).2
      lastIn firstIn)

end Partition

end Purelib.Geometry.Space.Box
