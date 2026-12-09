module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Basic

/-! Successive finite dyadic subdivisions retain the exact original leaf
order. Every original leaf corner remains a corner at every later depth,
so cached data at those same coordinates can be reused through refinement. -/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian

/-- A retained descendant of an original leaf occurs at the sum of the two original subdivision depths. -/
theorem mem_cells_add {depth extra : Nat} {box parent leaf : Box}
    (parentMember : parent ∈ cells depth box) (leafMember : leaf ∈ cells extra parent) :
    leaf ∈ cells (depth + extra) box := by
  rewrite [cells_add]
  exact Flatten.mem_flatMap.mpr ⟨parent, parentMember, leafMember⟩

/-- A child of an original retained leaf occurs at the next complete dyadic depth. -/
theorem child_mem_succ_of_mem {depth : Nat} {box leaf : Box} (member : leaf ∈ cells depth box)
    (xHigh yHigh : Bool) : child leaf xHigh yHigh ∈ cells (depth + 1) box := by
  rewrite [cells_add]
  exact Flatten.mem_flatMap.mpr ⟨leaf, member,
    mem_cells_succ.mpr ⟨xHigh, yHigh, List.mem_cons_self⟩⟩

/-- The complete ordered corner occurrences of the same original dyadic leaf spine. -/
@[expose] def cornerPoints (depth : Nat) (box : Box) : List Gaussian.Basic.Canonical :=
  (cells depth box).flatMap fun leaf =>
    [Corners.lowerLeft leaf, Corners.lowerRight leaf, Corners.upperRight leaf, Corners.upperLeft leaf]

/-- Every original leaf-corner occurrence remains a corner occurrence at the next complete depth. -/
theorem cornerPoints_succ {depth : Nat} {box : Box} {point : Gaussian.Basic.Canonical}
    (member : point ∈ cornerPoints depth box) : point ∈ cornerPoints (depth + 1) box := by
  rcases Flatten.mem_flatMap.mp member with ⟨leaf, leafMember, cornerMember⟩
  rcases Membership.mem_cons.mp cornerMember with same | remaining
  · subst point
    exact Flatten.mem_flatMap.mpr ⟨child leaf false false, child_mem_succ_of_mem leafMember false false,
      show Corners.lowerLeft leaf ∈ [Corners.lowerLeft (child leaf false false),
        Corners.lowerRight (child leaf false false), Corners.upperRight (child leaf false false),
          Corners.upperLeft (child leaf false false)] from List.mem_cons_self⟩
  · rcases Membership.mem_cons.mp remaining with same | remaining
    · subst point
      exact Flatten.mem_flatMap.mpr ⟨child leaf true false, child_mem_succ_of_mem leafMember true false,
        show Corners.lowerRight leaf ∈ [Corners.lowerLeft (child leaf true false),
          Corners.lowerRight (child leaf true false), Corners.upperRight (child leaf true false),
            Corners.upperLeft (child leaf true false)] from List.mem_cons_of_mem _ List.mem_cons_self⟩
    · rcases Membership.mem_cons.mp remaining with same | remaining
      · subst point
        exact Flatten.mem_flatMap.mpr ⟨child leaf true true, child_mem_succ_of_mem leafMember true true,
          show Corners.upperRight leaf ∈ [Corners.lowerLeft (child leaf true true),
            Corners.lowerRight (child leaf true true), Corners.upperRight (child leaf true true),
              Corners.upperLeft (child leaf true true)] from
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · rcases Membership.mem_cons.mp remaining with same | remaining
        · subst point
          exact Flatten.mem_flatMap.mpr ⟨child leaf false true, child_mem_succ_of_mem leafMember false true,
            show Corners.upperLeft leaf ∈ [Corners.lowerLeft (child leaf false true),
              Corners.lowerRight (child leaf false true), Corners.upperRight (child leaf false true),
                Corners.upperLeft (child leaf false true)] from
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
        · exact (List.not_mem_nil remaining).elim

/-- Additional finite subdivision depths preserve every original corner coordinate. -/
theorem cornerPoints_add (depth extra : Nat) (box : Box) {point : Gaussian.Basic.Canonical}
    (member : point ∈ cornerPoints depth box) : point ∈ cornerPoints (depth + extra) box := by
  induction extra with
  | zero => exact member
  | succ extra ih => exact cornerPoints_succ ih

/-- Ordered finite refinement depths preserve the original corner-coordinate support. -/
theorem cornerPoints_mono {depth later : Nat} (order : depth ≤ later) (box : Box)
    {point : Gaussian.Basic.Canonical} (member : point ∈ cornerPoints depth box) :
    point ∈ cornerPoints later box :=
  (Nat.add_sub_of_le order) ▸ cornerPoints_add depth (later - depth) box member

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
