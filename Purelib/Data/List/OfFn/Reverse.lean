module

import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Tactic.QuotientFreeOmega

/-!
# Reversing an original finite function table

The original enumeration reads the same entries at complementary bounded
indices. Structural table identities preserve their complete reversed order.
-/

namespace Purelib.Data.List.OfFn

open Purelib.Data.List

universe u

/-- Reversing an original finite table reads the same entries at their complementary bounded indices.

The original zero entry becomes the last entry. Each retained successor
tail becomes the complementary-index prefix of the same finite table,
without equating its indexing functions or changing its enumeration.
-/
public theorem reverse_ofFn {Alpha : Type u} {count : Nat} (reading : Fin count → Alpha) :
    (List.ofFn reading).reverse = List.ofFn (fun index => reading index.rev) := by
  induction count with
  | zero => rfl
  | succ count previous =>
      calc
        (List.ofFn reading).reverse =
            (List.ofFn (fun index : Fin count => reading index.succ)).reverse ++ [reading 0] := by
          rewrite [Basic.ofFn_succ, Reverse.reverse_cons]
          rfl
        _ = List.ofFn (fun index : Fin count => reading index.rev.succ) ++ [reading 0] :=
          congrArg (fun entries => entries ++ [reading 0])
            (previous (fun index : Fin count => reading index.succ))
        _ = List.ofFn (fun index : Fin count => reading index.castSucc.rev) ++
            [reading (Fin.last count).rev] := by
          have prefixReading := Basic.ofFn_congr (fun index : Fin count => show
              reading index.rev.succ = reading index.castSucc.rev from by
            apply congrArg reading
            apply Fin.ext
            have bound := index.isLt
            change count - (index.val + 1) + 1 = count + 1 - (index.val + 1)
            omega0)
          have last : (0 : Fin (count + 1)) = (Fin.last count).rev := by
            apply Fin.ext
            change 0 = count + 1 - (count + 1)
            omega0
          rewrite [prefixReading, last]
          rfl
        _ = List.ofFn (fun index : Fin (count + 1) => reading index.rev) :=
          (Basic.ofFn_succ_last
            (function := fun index : Fin (count + 1) => reading index.rev)).symm

end Purelib.Data.List.OfFn
