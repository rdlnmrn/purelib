module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection
-- The exact recomposition proof reduces the original cache append operation.

/-! # Split an actual safe-path cache at its original concatenation seam -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.ConnectionPreparation

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Split the original concatenated cache without selecting a grid or executing an axis.

A nonempty prefix keeps the exact first axis preparation. The returned
suffix starts at the actual retained prefix endpoint.
-/
def split {refinement : Nat} {positive : 0 < refinement} :
    {first junction last : Canonical} → (prefixPath : SafePath first junction) →
    (suffix : SafePath junction last) → {initial : Vec Canonical 2} →
    (prefixPath.append suffix).ConnectionPreparation refinement positive initial →
    (before : prefixPath.ConnectionPreparation refinement positive initial) ×
      suffix.ConnectionPreparation refinement positive before.value
  | _, _, _, .nil _, _, initial, prepared => ⟨⟨initial, rfl⟩, prepared⟩
  | _, _, _, .cons _ _ rest, suffix, _, prepared =>
      let remaining := split rest suffix prepared.2
      ⟨⟨prepared.1, remaining.1⟩, remaining.2⟩

/-- Rejoining the two returned caches recovers the entire original supplied cache. -/
theorem split_append {first junction last : Canonical} (prefixPath : SafePath first junction)
    (suffix : SafePath junction last) {refinement : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (prepared : (prefixPath.append suffix).ConnectionPreparation refinement positive initial) :
    let pieces := prepared.split prefixPath suffix
    pieces.1.append pieces.2 = prepared := by
  induction prefixPath generalizing initial with
  | nil _ => rfl
  | cons segment safe remaining prior =>
      exact congrArg
        (fun tail : (remaining.append suffix).ConnectionPreparation refinement positive prepared.head.value =>
          (⟨prepared.1, tail⟩ : (SafePath.cons segment safe (remaining.append suffix)).ConnectionPreparation
            refinement positive initial))
        (prior suffix prepared.tail)

/-- The actual ending value is the retained suffix ending value at this seam. -/
theorem split_value {first junction last : Canonical} (prefixPath : SafePath first junction)
    (suffix : SafePath junction last) {refinement : Nat} {positive : 0 < refinement} {initial : Vec Canonical 2}
    (prepared : (prefixPath.append suffix).ConnectionPreparation refinement positive initial) :
    prepared.value = (prepared.split prefixPath suffix).2.value :=
  let pieces := prepared.split prefixPath suffix
  (congrArg (fun cached : (prefixPath.append suffix).ConnectionPreparation refinement positive initial =>
    cached.value) (split_append prefixPath suffix prepared).symm).trans (append_value pieces.1 pieces.2)

end Purelib.Curves.Legendre.Paths.SafePath.ConnectionPreparation

end
