module

import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Bijection.Search
import Purelib.Data.List.Nodup

/-! # Exact finite sum transport along retained bijections -/

public section

namespace Purelib.Data.Fin.Bijection

open Purelib.Algebra.FiniteSum.Fin

universe u

/-- A retained finite bijection preserves the complete sum of its target values.

Both original dimensions and the explicit forward and backward maps are
retained. A finite rectangular sum uses their pointwise inverse laws to
identify each target's unique source occurrence, including empty families.
-/
theorem sum_forward {K : Type u} [CommRing K] {sourceCount targetCount : Nat}
    (bijection : Fin.Bijection sourceCount targetCount) (value : Fin targetCount → K) :
    sumFin (fun source => value (bijection.forward source)) = sumFin value := by
  calc
    _ = sumFin (fun source : Fin sourceCount =>
        sumFin (fun target : Fin targetCount => if target = bijection.forward source then value target else 0)) := by
      apply sumFin_congr
      intro source
      exact (sumFin_ite_eq (bijection.forward source) value).symm
    _ = sumFin (fun target : Fin targetCount =>
        sumFin (fun source : Fin sourceCount => if target = bijection.forward source then value target else 0)) :=
      sumFin_swap _
    _ = sumFin value := by
      apply sumFin_congr
      intro target
      calc
        _ = sumFin (fun source : Fin sourceCount =>
            if source = bijection.backward target then value target else 0) := by
          apply sumFin_congr
          intro source
          by_cases same : source = bijection.backward target
          · subst source
            rewrite [bijection.forward_backward, ite_eq_left rfl, ite_eq_left rfl]
            rfl
          · have different : target ≠ bijection.forward source := by
              intro equal
              exact same ((bijection.backward_forward source).symm.trans (congrArg bijection.backward equal.symm))
            rewrite [ite_eq_right different, ite_eq_right same]
            rfl
        _ = value target := sumFin_ite_eq (bijection.backward target) (fun _ => value target)

namespace Orbit

open Purelib.Data.List

/-- Reading a retained single-cycle orbit preserves the complete original finite sum.

The original orbit's stored length equals the original carrier size, and
its duplicate-free labels define an explicit finite bijection. Sum
transport uses that same retained spine without producing another orbit
or changing any scalar reading.
-/
theorem sum_get_of_singleCycle {K : Type u} [CommRing K] {count : Nat}
    {matching : Bijection count count} {base : Fin count}
    (orbit : matching.Orbit base) (cycle : IsSingleCycle matching) (value : Fin count → K) :
    sumFin (fun index : Fin orbit.labels.length => value (orbit.get index)) = sumFin value := by
  have length := orbit.length_eq_of_singleCycle cycle
  let map := fun index : Fin count => orbit.get (Fin.cast length.symm index)
  have injective : Function.Injective map := by
    intro first last same
    apply Fin.ext
    exact Nodup.getElem_index_injective orbit.labels_nodup
      (Fin.cast length.symm first).isLt (Fin.cast length.symm last).isLt same
  let indices := Bijection.ofInjectiveEndomap map injective
  calc
    _ = sumFin (fun index : Fin count => value (indices.forward index)) := by
      apply sumFin_congr_size length
      intro first last samePosition
      have sameIndex : first = Fin.cast length.symm last := Fin.ext samePosition
      exact (congrArg (fun index => value (orbit.get index)) sameIndex).trans
        (congrArg value (ofInjectiveEndomap_forward map injective last)).symm
    _ = sumFin value := indices.sum_forward value

end Orbit

end Purelib.Data.Fin.Bijection
