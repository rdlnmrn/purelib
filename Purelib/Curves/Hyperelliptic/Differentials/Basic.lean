module

public import Purelib.Data.Fin.Family

/-! # Standard monomial differential indices of a double cover -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basic

open Purelib.Data.Fin

/-- The standard differential `x^k dx/y`, indexed by the original genus.

This is the single denominator family of the common consecutive family
index. Its retained `index` field has the original bound `Fin genus`. -/
abbrev Differential (genus : Nat) := Family.Index genus 1 (fun _ => genus)

/-- Read the natural x exponent of the original standard differential index. -/
@[expose] def Differential.exponent {genus : Nat} (differential : Differential genus) : Nat :=
  differential.index.val

/-- The shared family readback has the same original x exponent. -/
theorem Differential.exponent_eq_entry {genus : Nat} (differential : Differential genus) :
    differential.exponent = differential.entry.val :=
  differential.entry_single_val.symm

/-- Read the positive denominator power from the retained one-family index. -/
@[expose] def Differential.denominatorPower {genus : Nat} (differential : Differential genus) : Nat :=
  differential.family.val + 1

/-- Every standard double-cover differential has denominator power one. -/
theorem Differential.denominatorPower_eq_one {genus : Nat} (differential : Differential genus) :
    differential.denominatorPower = 1 := by
  unfold denominatorPower
  rw [Family.Index.family_single]

end Purelib.Curves.Hyperelliptic.Differentials.Basic
