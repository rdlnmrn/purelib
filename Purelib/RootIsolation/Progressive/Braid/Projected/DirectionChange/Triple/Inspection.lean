module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Sample
import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup

/-! # Recognize the original pair triangle of a simultaneous phase class

The class must consist of exactly three occurrences. Bounded inspection
chooses the three original class addresses with the required directed
incidences. Failure records the actual cardinality or rules out any
triangle on the original entries.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder.Group.Triangle

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Product
open Purelib.Data.List

universe u

variable {count : Nat} {Item : Type u} {source : Item → GeometricApproximation}
  {code : Item → Fin (count * count)} {group : Group source}

/-- Read the unchanged original pair code at a retained class address. -/
private def atEntry (code : Item → Fin (count * count)) (group : Group source)
    (entry : Fin group.entries.length) : Fin (count * count) :=
  code (group.entries.get entry).1

/-- The three original labels of the shape are distinct. -/
@[expose] public def Distinct (triangle : Triangle code group) : Prop :=
  let left := Code.left (m := count) (n := count) (code (group.entries.get triangle.inner).1)
  let middle := Code.right (m := count) (n := count) (code (group.entries.get triangle.inner).1)
  let right := Code.right (m := count) (n := count) (code (group.entries.get triangle.outer).1)
  left ≠ middle ∧ left ≠ right ∧ middle ≠ right

set_option genInjectivity false in
/-- A three-owner triangle uses every occurrence of the exact original class. -/
public structure Whole (code : Item → Fin (count * count)) (group : Group source) where
  /-- The three chosen original occurrences and their directed incidences. -/
  triangle : Triangle code group
  /-- The original class has exactly three entries. -/
  size : group.entries.length = 3
  /-- The chosen original owner labels are genuinely distinct. -/
  distinct : triangle.Distinct
  /-- Every original class address is one of the three chosen addresses. -/
  covers : ∀ index, index = triangle.inner ∨ index = triangle.outer ∨ index = triangle.final

set_option genInjectivity false in
/-- The precise obstruction to reading a whole three-owner triangle from this class. -/
public inductive Rejected (code : Item → Fin (count * count)) (group : Group source) where
  /-- The original cardinality differs from three. -/
  | cardinality (different : group.entries.length ≠ 3)
  /-- The three displayed entries admit no directed triangle on three distinct labels. -/
  | incidence (size : group.entries.length = 3)
      (missing : ¬ Nonempty (Whole code group))

/-- A fourth address distinct from a displayed triple would exceed the original finite class. -/
private theorem cover_three {size : Nat} (three : size = 3) {i j k : Fin size}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (index : Fin size) :
    index = i ∨ index = j ∨ index = k := by
  by_cases atI : index = i
  · exact Or.inl atI
  by_cases atJ : index = j
  · exact Or.inr (Or.inl atJ)
  by_cases atK : index = k
  · exact Or.inr (Or.inr atK)
  have triple : ([i, j, k] : List (Fin size)).Nodup := by
    apply List.Pairwise.cons
    · intro label member
      rcases Membership.mem_cons.mp member with atJ | atK
      · exact atJ ▸ ij
      · exact (Membership.mem_singleton.mp atK) ▸ ik
    · apply List.Pairwise.cons
      · intro label member
        exact (Membership.mem_singleton.mp member) ▸ jk
      · exact Nodup.nodup_singleton k
  have four : ([index, i, j, k] : List (Fin size)).Nodup := by
    apply List.Pairwise.cons _ triple
    intro label member
    rcases Membership.mem_cons.mp member with first | rest
    · exact first ▸ atI
    · rcases Membership.mem_cons.mp rest with second | last
      · exact second ▸ atJ
      · exact (Membership.mem_singleton.mp last) ▸ atK
  have carrier : (List.ofFn fun entry : Fin size => entry).Nodup :=
    OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)
  have bounded := Nodup.nodup_length_le_of_mem four carrier
    (fun entry _ => OfFn.Basic.mem_ofFn.mpr ⟨entry, rfl⟩)
  rw [OfFn.Basic.length_ofFn] at bounded
  change 4 ≤ size at bounded
  rw [three] at bounded
  exact (Nat.not_succ_le_self 3 bounded).elim

/-- A directed triangle on distinct labels necessarily uses distinct original class addresses. -/
private def Whole.fromTriangle (triangle : Triangle code group)
    (size : group.entries.length = 3) (distinct : triangle.Distinct) : Whole code group := by
  have different := distinct
  unfold Distinct at different
  have innerOuter : triangle.inner ≠ triangle.outer := by
    intro same
    have ends := congrArg (fun index =>
      Code.right (m := count) (n := count) (atEntry code group index)) same
    exact different.2.2 ends
  have innerFinal : triangle.inner ≠ triangle.final := by
    intro same
    have sides := congrArg (fun index =>
      Code.left (m := count) (n := count) (atEntry code group index)) same
    exact different.1 (sides.trans triangle.sameMiddle)
  have outerFinal : triangle.outer ≠ triangle.final := by
    intro same
    have sides := congrArg (fun index =>
      Code.left (m := count) (n := count) (atEntry code group index)) same
    exact different.1 (triangle.sameLeft.symm.trans (sides.trans triangle.sameMiddle))
  exact ⟨triangle, size, distinct, cover_three size innerOuter innerFinal outerFinal⟩

/-- The actual incidence and distinct-label tests at three original addresses. -/
private def Fits (code : Item → Fin (count * count)) (group : Group source)
    (i j k : Fin group.entries.length) : Prop :=
  let left := Code.left (m := count) (n := count) (atEntry code group i)
  let middle := Code.right (m := count) (n := count) (atEntry code group i)
  let right := Code.right (m := count) (n := count) (atEntry code group j)
  (Code.left (m := count) (n := count) (atEntry code group j) = left ∧
    Code.left (m := count) (n := count) (atEntry code group k) = middle ∧
    Code.right (m := count) (n := count) (atEntry code group k) = right) ∧
    (left ≠ middle ∧ left ≠ right ∧ middle ≠ right)

/-- All six tests compare actual finite labels. -/
private instance fitsDecidable (code : Item → Fin (count * count)) (group : Group source)
    (i j k : Fin group.entries.length) : Decidable (Fits code group i j k) := by
  unfold Fits
  infer_instance

/-- One address in the finite cube reads the three original class positions. -/
private def FitsAt (code : Item → Fin (count * count)) (group : Group source)
    (entry : Fin ((group.entries.length * group.entries.length) * group.entries.length)) : Prop :=
  Fits code group (Code.left (Code.left entry)) (Code.right (Code.left entry)) (Code.right entry)

/-- Each finite cube address has a decidable original incidence test. -/
private instance fitsAtDecidable (code : Item → Fin (count * count)) (group : Group source)
    (entry : Fin ((group.entries.length * group.entries.length) * group.entries.length)) :
    Decidable (FitsAt code group entry) := by
  unfold FitsAt
  infer_instance

/-- Read the exact whole-class triangle or its typed obstruction without altering the original entries. -/
public def inspect (code : Item → Fin (count * count)) (group : Group source) :
    Sum (Rejected code group) (Whole code group) :=
  if size : group.entries.length = 3 then
    match Purelib.Data.Fin.Check.check (fun entry => ¬ FitsAt code group entry) with
    | .valid rejected => .inl (.incidence size (fun ⟨whole⟩ => by
      let i := whole.triangle.inner
      let j := whole.triangle.outer
      let k := whole.triangle.final
      have expected : Fits code group i j k :=
        ⟨⟨whole.triangle.sameLeft, whole.triangle.sameMiddle, whole.triangle.sameRight⟩, whole.distinct⟩
      have failed := rejected (Code.encodePair (Code.encodePair (i, j), k))
      unfold FitsAt at failed
      rw [Code.left_encode, Code.left_encode, Code.right_encode, Code.right_encode] at failed
      exact failed expected))
    | .invalid entry notRejected =>
      if fits : FitsAt code group entry then
        let triangle : Triangle code group :=
          ⟨Code.left (Code.left entry), Code.right (Code.left entry), Code.right entry,
            fits.1.1, fits.1.2.1, fits.1.2.2⟩
        .inr (Whole.fromTriangle triangle size fits.2)
      else False.elim (notRejected fits)
  else .inl (.cardinality size)

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.PhaseOrder.Group.Triangle
