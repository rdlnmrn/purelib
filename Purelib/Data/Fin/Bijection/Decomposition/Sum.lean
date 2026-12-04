module

public import Purelib.Data.Fin.Bijection.Decomposition
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.List.Rat.Linear

/-! # Exact finite rational sums over all retained bijection components -/

namespace Purelib.Data.Fin.Bijection.Decomposition

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (flatMap_sum sum_congr sum_permutation)
open Purelib.Data.Rat.Fraction (Rational)

variable {count : Nat} {bijection : Bijection count count}
variable {carrier : List (Fin count)}

/-- Flattening the actual components permutes the original duplicate-free carrier. -/
public theorem permutation (saved : Decomposition bijection carrier) (unique : carrier.Nodup) :
    List.Perm (saved.components.flatMap Component.nodes) carrier :=
  Permutation.of_nodup_mem_iff saved.unique unique saved.covered

/-- The ordered finite sum agrees with the materialized list of the same coefficient occurrences. -/
private theorem sumFin_list : ∀ {n : Nat} (read : Fin n → Rational), sumFin read = (List.ofFn read).sum
  | 0, _ => rfl
  | n + 1, read => by
    rw [sumFin_succ, OfFn.Basic.ofFn_succ]
    change read 0 + sumFin (fun i : Fin n => read i.succ) =
      read 0 + (List.ofFn (fun i : Fin n => read i.succ)).sum
    rw [sumFin_list]

/-- The sum on a retained orbit is the signed sum over its exact cached original node word. -/
private theorem orbit_sum {start : Fin count} (orbit : Orbit bijection start) (read : Fin count → Rational) :
    (orbit.nodes.map read).sum = sumFin (fun slot => read (orbit.node slot)) := by
  rw [orbit.nodes_eq, OfFn.Basic.map_ofFn, sumFin_list]
  exact congrArg List.sum (OfFn.Basic.ofFn_congr (fun slot => congrArg read (orbit.node_eq slot).symm))

/-- The original finite total equals the signed sum of every actual disjoint component total.

The retained decomposition supplies the exhaustive partition of the
original bounded carrier. Both sides apply the same rational coefficient
to each actual original index once, even when several coefficient values
agree or the carrier is empty.
-/
public theorem sum_components (saved : Decomposition bijection (List.ofFn fun index : Fin count => index))
    (read : Fin count → Rational) :
    sumFin read = (saved.components.map fun component =>
      sumFin (fun slot => read (component.orbit.node slot))).sum := by
  have distinct := OfFn.Nodup.nodup_ofFn_of_injective (fun (a b : Fin count) (same : a = b) => same)
  calc
    _ = ((List.ofFn fun index : Fin count => index).map read).sum := by
      rw [sumFin_list, OfFn.Basic.map_ofFn]
      rfl
    _ = ((saved.components.flatMap Component.nodes).map read).sum :=
      (sum_permutation read (saved.permutation distinct)).symm
    _ = (saved.components.map fun component => (component.nodes.map read).sum).sum :=
      flatMap_sum Component.nodes read saved.components
    _ = _ := sum_congr _ _ _ (fun component _ => orbit_sum component.orbit read)

end Purelib.Data.Fin.Bijection.Decomposition
