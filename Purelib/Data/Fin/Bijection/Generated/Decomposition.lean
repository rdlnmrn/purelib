module

public import Purelib.Data.Fin.Bijection.Generated.Star

/-!
# Finite permutation decomposition

Successive corrections fix the original indices in descending order. Each
correction is recorded as a word in the same star family, and inversion of
the completed correction word recovers the original bijection pointwise.
-/

public section

namespace Purelib.Data.Fin.Bijection.Action.Generated

open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Transposition (transposition fixAt)

/-- Record the corrections for the first `fuel` indices of an original bijection.

The supplied bound makes every corrected index an original finite index.
Each step computes the current image once and retains the corresponding
star word before proceeding with the corrected bijection.
-/
@[expose] def correctionWord {count : Nat} (base : Fin count) :
    (fuel : Nat) → fuel ≤ count → Bijection count count → Word count
  | 0, _, _ => []
  | fuel + 1, bound, bijection =>
      let index : Fin count := ⟨fuel, Nat.lt_of_succ_le bound⟩
      starWord base index (bijection.forward index) ++
        correctionWord base fuel (Nat.le_trans (Nat.le_succ fuel) bound) (fixAt bijection index)

/-- A correction word preserves a fixed index beyond its original correction range. -/
private theorem correctionWord_preserves {count : Nat} (base : Fin count) :
    ∀ (fuel : Nat) (bound : fuel ≤ count) (bijection : Bijection count count) (index : Fin count),
      fuel ≤ index.val → bijection.forward index = index →
        ((correctionWord base fuel bound bijection).bijection (star base)).forward index = index := by
  intro fuel
  induction fuel with
  | zero =>
      intro bound bijection index outside fixed
      rfl
  | succ fuel ih =>
      intro bound bijection index outside fixed
      let selected : Fin count := ⟨fuel, Nat.lt_of_succ_le bound⟩
      let next := fixAt bijection selected
      have distinct : index ≠ selected := by
        intro same
        have value : index.val = fuel := congrArg Fin.val same
        rewrite [value] at outside
        exact (Nat.not_succ_le_self fuel outside)
      have nextFixed : next.forward index = index :=
        Transposition.fixAt_preserves bijection selected index distinct fixed
      have correctionFixed :
          ((starWord base selected (bijection.forward selected)).bijection (star base)).forward index = index := by
        calc
          _ = (transposition selected (bijection.forward selected)).forward index :=
            starWord_bijection base selected (bijection.forward selected) index
          _ = index := by
            have preserved := Transposition.fixAt_preserves bijection selected index distinct fixed
            change Transposition.swapIndices selected (bijection.forward selected) (bijection.forward index) = index
              at preserved
            rewrite [fixed] at preserved
            exact preserved
      change (((starWord base selected (bijection.forward selected)) ++
        correctionWord base fuel (Nat.le_trans (Nat.le_succ fuel) bound) next).bijection (star base)).forward
          index = index
      calc
        _ = ((correctionWord base fuel (Nat.le_trans (Nat.le_succ fuel) bound) next).bijection
            (star base)).forward
              (((starWord base selected (bijection.forward selected)).bijection (star base)).forward index) :=
          Word.bijection_append (star base) _ _ index
        _ = ((correctionWord base fuel (Nat.le_trans (Nat.le_succ fuel) bound) next).bijection
            (star base)).forward index := congrArg _ correctionFixed
        _ = index := ih _ next index (Nat.le_trans (Nat.le_succ fuel) outside) nextFixed

/-- The correction word sends each original image in its correction range back to its own index. -/
private theorem correctionWord_correct {count : Nat} (base : Fin count) :
    ∀ (fuel : Nat) (bound : fuel ≤ count) (bijection : Bijection count count) (index : Fin count),
      index.val < fuel →
        ((correctionWord base fuel bound bijection).bijection (star base)).forward
          (bijection.forward index) = index := by
  intro fuel
  induction fuel with
  | zero =>
      intro bound bijection index inside
      exact False.elim (Nat.not_lt_zero _ inside)
  | succ fuel ih =>
      intro bound bijection index inside
      let selected : Fin count := ⟨fuel, Nat.lt_of_succ_le bound⟩
      let next := fixAt bijection selected
      have correction :
          ((starWord base selected (bijection.forward selected)).bijection (star base)).forward
              (bijection.forward index) = next.forward index :=
        starWord_bijection base selected (bijection.forward selected) (bijection.forward index)
      change (((starWord base selected (bijection.forward selected)) ++
        correctionWord base fuel (Nat.le_trans (Nat.le_succ fuel) bound) next).bijection (star base)).forward
          (bijection.forward index) = index
      calc
        _ = ((correctionWord base fuel (Nat.le_trans (Nat.le_succ fuel) bound) next).bijection
            (star base)).forward
              (((starWord base selected (bijection.forward selected)).bijection (star base)).forward
                (bijection.forward index)) := Word.bijection_append (star base) _ _ _
        _ = ((correctionWord base fuel (Nat.le_trans (Nat.le_succ fuel) bound) next).bijection
            (star base)).forward (next.forward index) := congrArg _ correction
        _ = index := by
          by_cases last : index.val = fuel
          · have same : index = selected := Fin.ext last
            rewrite [same, Transposition.fixAt_selected]
            exact correctionWord_preserves base fuel _ next selected (Nat.le_refl fuel)
              (Transposition.fixAt_selected bijection selected)
          · have smaller : index.val < fuel := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ inside) last
            exact ih _ next index smaller

/-- Construct a star word for the original finite bijection.

The correction word returns every original image to its source. Reversing its
retained occurrences therefore gives the original forward permutation.
-/
@[expose] def decompositionWord {count : Nat} (base : Fin count) (bijection : Bijection count count) : Word count :=
  (correctionWord base count (Nat.le_refl count) bijection).inverse

/-- The constructed word agrees pointwise with the original bijection. -/
theorem decompositionWord_bijection {count : Nat} (base : Fin count) (bijection : Bijection count count) :
    Bijection.Same ((decompositionWord base bijection).bijection (star base)) bijection := by
  let correction := correctionWord base count (Nat.le_refl count) bijection
  have inverse : Bijection.Same (correction.bijection (star base)) bijection.reverse := by
    intro target
    have returned := correctionWord_correct base count (Nat.le_refl count) bijection
      (bijection.backward target) (bijection.backward target).isLt
    rewrite [bijection.forward_backward] at returned
    exact returned
  exact Bijection.same_trans (Word.bijection_inverse (star base) correction)
    (Bijection.Basic.reverse_same inverse)

/-- The star family generates the original finite bijection. -/
theorem star_contains {count : Nat} (base : Fin count) (bijection : Bijection count count) :
    (generated (star base)).contains bijection :=
  .same (Word.member (star base) (decompositionWord base bijection))
    (decompositionWord_bijection base bijection)

/-- Any action containing the fixed star family contains every original bijection. -/
theorem contains_of_stars {count : Nat} (base : Fin count) (target : Action count)
    (stars : ∀ index, target.contains (star base index)) (bijection : Bijection count count) :
    target.contains bijection :=
  generated_included (star base) target stars (star_contains base bijection)

/-- Adjacent swaps on a nonempty finite carrier generate its full action.

The original consecutive swaps give each star swap by successive
conjugation. The bounded star decomposition then supplies every original
bijection without enumerating the permutation group.
-/
theorem contains_of_adjacent (count : Nat) (target : Action (count + 1))
    (adjacent : ∀ index : Fin count, target.contains (transposition index.castSucc index.succ))
    (bijection : Bijection (count + 1) (count + 1)) : target.contains bijection := by
  have identityStar : Bijection.Same (Bijection.identity (count + 1)) (star 0 0) := by
    change Bijection.Same ((starWord (0 : Fin (count + 1)) 0 0).bijection (star 0)) (transposition 0 0)
    exact starWord_bijection 0 0 0
  have starAt : ∀ (index : Nat) (bound : index < count + 1),
      target.contains (transposition (0 : Fin (count + 1)) ⟨index, bound⟩) := by
    intro index
    induction index with
    | zero =>
        intro bound
        exact target.same identityStar target.identity
    | succ index ih =>
        intro bound
        let previous : Fin (count + 1) := ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩
        let next : Fin (count + 1) := ⟨index + 1, bound⟩
        let edge : Fin count := ⟨index, Nat.lt_of_succ_lt_succ bound⟩
        have edgeMember : target.contains (transposition previous next) := adjacent edge
        by_cases first : index = 0
        · subst index
          exact edgeMember
        · have previousNonzero : (0 : Fin (count + 1)) ≠ previous := by
            intro equal
            exact first (congrArg Fin.val equal).symm
          have nextNonzero : (0 : Fin (count + 1)) ≠ next := by
            intro equal
            exact Nat.succ_ne_zero index (congrArg Fin.val equal).symm
          have distinct : previous ≠ next := by
            intro equal
            exact (Nat.ne_of_lt (Nat.lt_succ_self index)) (congrArg Fin.val equal)
          have previousMember : target.contains (transposition (0 : Fin (count + 1)) previous) :=
            ih (Nat.lt_trans (Nat.lt_succ_self index) bound)
          exact target.same (Transposition.transposition_conjugate previousNonzero nextNonzero distinct)
            (target.comp (target.comp previousMember edgeMember) previousMember)
  have stars : ∀ index : Fin (count + 1), target.contains (star 0 index) := by
    intro index
    exact starAt index.val index.isLt
  exact contains_of_stars 0 target stars bijection

end Purelib.Data.Fin.Bijection.Action.Generated
