module

import Purelib.Data.List.OfFn.Basic

/-! Finite selection of a least eligible index for a decidable total preorder. -/

public section

namespace Purelib.Data.Fin

set_option genInjectivity false in
/-- An eligible index attaining the minimum, or a proof that every index is ineligible. -/
inductive Minimum {n : Nat} (eligible : Fin n → Prop) (order : Fin n → Fin n → Prop) where
  /-- No index satisfies the eligibility test. -/
  | absent (excluded : ∀ i, ¬ eligible i)
  /-- Every eligible index is bounded below by the displayed one. -/
  | found (index : Fin n) (admitted : eligible index) (least : ∀ j, eligible j → order index j)

namespace Minimum

set_option genInjectivity false in
private inductive OnList {α : Type} (eligible : α → Prop) (order : α → α → Prop) (xs : List α) where
  | absent (excluded : ∀ i ∈ xs, ¬ eligible i)
  | found (index : α) (member : index ∈ xs) (admitted : eligible index)
      (least : ∀ j ∈ xs, eligible j → order index j)

private def scan {α : Type} (eligible : α → Prop) [DecidablePred eligible] (order : α → α → Prop)
    [DecidableRel order] (total : ∀ i j, order i j ∨ order j i)
    (trans : ∀ i j k, order i j → order j k → order i k) : (xs : List α) → OnList eligible order xs
  | [] => .absent (fun _ m => nomatch m)
  | x :: xs =>
    match scan eligible order total trans xs with
    | .absent excluded =>
      if hx : eligible x then
        .found x (.head _) hx (by
          intro j mem hj
          cases mem with
          | head => exact (total x x).elim id id
          | tail _ m => exact (excluded j m hj).elim)
      else .absent (by
        intro j mem
        cases mem with
        | head => exact hx
        | tail _ m => exact excluded j m)
    | .found y mem hy least =>
      if hx : eligible x then
        if le : order x y then
          .found x (.head _) hx (by
            intro j member hj
            cases member with
            | head => exact (total x x).elim id id
            | tail _ m => exact trans x y j le (least j m hj))
        else .found y (.tail _ mem) hy (by
          intro j member hj
          cases member with
          | head => exact (total x y).resolve_left le
          | tail _ m => exact least j m hj)
      else .found y (.tail _ mem) hy (by
        intro j member hj
        cases member with
        | head => exact (hx hj).elim
        | tail _ m => exact least j m hj)

/-- Search the complete list of indices, retaining the original index and its extremal property. -/
def choose {n : Nat} (eligible : Fin n → Prop) [DecidablePred eligible] (order : Fin n → Fin n → Prop)
    [DecidableRel order] (total : ∀ i j, order i j ∨ order j i)
    (trans : ∀ i j k, order i j → order j k → order i k) : Minimum eligible order :=
  let xs := List.ofFn (fun i : Fin n => i)
  have covered (i : Fin n) : i ∈ xs := Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩
  match scan eligible order total trans xs with
  | .absent h => .absent (fun i => h i (covered i))
  | .found i _ hi least => .found i hi (fun j => least j (covered j))

/-- Return the least eligible index in the original coordinate order, or exclude every coordinate. -/
def first {n : Nat} (eligible : Fin n → Prop) [DecidablePred eligible] :
    Minimum eligible (fun i j => i.val ≤ j.val) :=
  choose eligible (fun i j => i.val ≤ j.val) (fun i j => Nat.le_total i.val j.val) (fun _ _ _ => Nat.le_trans)

end Minimum

end Purelib.Data.Fin
