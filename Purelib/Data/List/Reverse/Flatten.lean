module

import Purelib.Data.List.Reverse
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append

/-! Reversal retains the full block order of a finite flat-map and flattening. -/

namespace Purelib.Data.List.Reverse

open Purelib.Data.List

universe u v

/-- Reversing a flat-map reverses both its original source order and each retained output block.

Structural recursion preserves every occurrence and the unchanged inner lists.
No equality of list-valued functions is required.
-/
public theorem reverse_flatMap {Alpha : Type u} {Beta : Type v}
    (function : Alpha → List Beta) : ∀ values : List Alpha,
    (values.flatMap function).reverse =
      values.reverse.flatMap (fun value => (function value).reverse)
  | [] => rfl
  | head :: tail => by
      change (function head ++ tail.flatMap function).reverse =
        (head :: tail).reverse.flatMap (fun value => (function value).reverse)
      rewrite [reverse_append, reverse_flatMap function tail, reverse_cons,
        Flatten.flatMap_append]
      exact congrArg (List.append
        (tail.reverse.flatMap (fun value => (function value).reverse)))
          (Append.append_nil (function head).reverse).symm

/-- Reversing flattened original blocks reverses their order and every retained block.

The original finite block spine and each block retain their entries and
multiplicities. The same flat-map reversal accounts for both reversals.
-/
public theorem reverse_flatten {Item : Type u} (blocks : List (List Item)) :
    blocks.flatten.reverse = (blocks.reverse.map List.reverse).flatten :=
  (congrArg List.reverse (Flatten.flatten_eq_flatMap blocks)).trans
    ((reverse_flatMap (fun block : List Item => block) blocks).trans
      ((Flatten.flatMap_map (fun block : List Item => block) List.reverse blocks.reverse).symm.trans
        (Flatten.flatten_eq_flatMap (blocks.reverse.map List.reverse)).symm))

end Purelib.Data.List.Reverse
