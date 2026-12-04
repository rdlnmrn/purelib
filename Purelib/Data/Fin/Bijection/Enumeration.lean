module

public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.List.OfFn.Nodup

/-!
# Ordered finite tables along original bijections

Both retained inverse maps certify a permutation of all original index
occurrences. Mapping a supplied value family preserves multiplicities,
even when different original indices have equal projected values.
-/

namespace Purelib.Data.Fin.Bijection

open Purelib.Data.List

universe u

/-- Materializing a supplied family along a retained finite bijection preserves every occurrence up to permutation.

Both original index owners and the supplied projected values are retained.
Equal values from distinct original indices keep their multiplicities.
-/
public theorem ofFn_perm {sourceCount targetCount : Nat} {Value : Type u}
    (bijection : Bijection sourceCount targetCount) (values : Fin targetCount → Value) :
    List.Perm (List.ofFn (fun source => values (bijection.forward source))) (List.ofFn values) := by
  have indices : List.Perm (List.ofFn bijection.forward) (List.ofFn (fun target : Fin targetCount => target)) := by
    apply Permutation.of_nodup_mem_iff
      (OfFn.Nodup.nodup_ofFn_of_injective bijection.forward_injective)
      (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal))
    intro target
    constructor
    · intro _
      exact OfFn.Basic.mem_ofFn.mpr ⟨target, rfl⟩
    · intro _
      exact OfFn.Basic.mem_ofFn.mpr ⟨bijection.backward target, bijection.forward_backward target⟩
  have mapped := Permutation.map values indices
  rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at mapped
  exact mapped

end Purelib.Data.Fin.Bijection
