module

public import Init.Data.List.Scan.Basic
import all Init.Control.Id
import all Init.Data.List.Scan.Basic

/-!
# Finite observations of the original list scan

The original scan producer is unchanged. Its ordinary Core observation
proofs retain function extensionality through the monadic recursion laws.
`import all` reduces the original authored private `List.scanAuxM.go` body
and the original identity-monad operation instance in `Init.Control.Id`.
Only these finite accumulator observations need those bodies. Keeping this
module at the original Core scan avoids a separate public accumulator of the
same name in Batteries. The explicit original reversal-concatenation law
lets clients supply its checked owner without importing that separate
accumulator here. No compiler-private names or alternative scan operation
are used.
-/

public section

namespace Purelib.Data.List.Scan

variable {Alpha : Type u} {Beta : Type v}

/-- The original finite identity-monad accumulator keeps its supplied suffix unchanged. -/
private theorem go_append (function : Beta → Alpha → Beta) :
    ∀ (entries : List Alpha) (initial : Beta) (suffix : List Beta),
      (List.scanAuxM.go (m := Id) (fun first second => pure (function first second)) entries initial suffix).run =
        (List.scanAuxM.go (m := Id) (fun first second => pure (function first second)) entries initial []).run ++ suffix
  | [], _, _ => rfl
  | head :: remaining, initial, suffix => by
      change (List.scanAuxM.go (m := Id) (fun first second => pure (function first second))
          remaining (function initial head) (initial :: suffix)).run =
        (List.scanAuxM.go (m := Id) (fun first second => pure (function first second))
          remaining (function initial head) [initial]).run ++ suffix
      rewrite [go_append function remaining (function initial head) (initial :: suffix),
        go_append function remaining (function initial head) [initial]]
      exact (List.append_assoc _ [initial] suffix).symm

/-- Scanning the empty original list retains exactly the supplied initial reading. -/
theorem scanl_nil (function : Beta → Alpha → Beta) (initial : Beta) :
    List.scanl function initial [] = [initial] := by
  exact Eq.trans (show _ = [initial] from rfl) (Eq.refl _)

section

variable (reverseAppend : ∀ first second : List Beta,
  (first ++ second).reverse = second.reverse ++ first.reverse)
include reverseAppend

/-- The original scan retains its current reading and scans the same tail from the actual updated accumulator.

The supplied law is for the original reversal of concatenation. Its explicit
owner lets a client retain a constructive proof route without changing the
scan producer or importing a different same-named private accumulator.
-/
theorem scanl_cons (function : Beta → Alpha → Beta) (initial : Beta) (head : Alpha) (remaining : List Alpha) :
    List.scanl function initial (head :: remaining) =
      initial :: List.scanl function (function initial head) remaining := by
  dsimp only [List.scanl, List.scanlM, List.scanAuxM, Functor.map, Id.run]
  change ((List.scanAuxM.go (m := Id) (fun first second => pure (function first second))
      remaining (function initial head) [initial]).run).reverse =
    initial :: ((List.scanAuxM.go (m := Id) (fun first second => pure (function first second))
      remaining (function initial head) []).run).reverse
  rewrite [go_append function remaining (function initial head) [initial], reverseAppend]
  rfl

/-- The original scan retains one endpoint reading more than its actual original finite input list. -/
theorem length_scanl (function : Beta → Alpha → Beta) : ∀ (entries : List Alpha) (initial : Beta),
    (List.scanl function initial entries).length = entries.length + 1
  | [], initial => by rewrite [scanl_nil]; rfl
  | head :: remaining, initial => by
      rewrite [scanl_cons reverseAppend, List.length_cons, length_scanl function remaining (function initial head)]
      rfl

/-- A bounded original scan reading is the same original fold over the exact preceding occurrence prefix. -/
theorem getElem_scanl (function : Beta → Alpha → Beta) :
    ∀ (entries : List Alpha) (initial : Beta) (index : Nat)
      (bound : index < (List.scanl function initial entries).length),
      (List.scanl function initial entries)[index]'bound = (entries.take index).foldl function initial
  | [], initial, 0, bound => (getElem_congr (scanl_nil function initial) rfl bound).trans (Eq.refl _)
  | [], initial, index + 1, bound => by
      have length : (List.scanl function initial []).length = 1 := length_scanl reverseAppend function [] initial
      have impossible : index + 1 < 1 := length ▸ bound
      exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ impossible))
  | head :: remaining, initial, index, bound => by
      apply (getElem_congr (scanl_cons reverseAppend function initial head remaining) rfl bound).trans
      cases index with
      | zero => rfl
      | succ index =>
          have tailBound : index < (List.scanl function (function initial head) remaining).length := by
            rewrite [length_scanl reverseAppend] at bound ⊢
            exact Nat.lt_of_succ_lt_succ bound
          exact getElem_scanl function remaining (function initial head) index tailBound

/-- Scanning concatenated original occurrences retains the first scan and the actual updated tail scan.

The original fold supplies the accumulator at the join. Its first repeated
reading is dropped once, retaining every actual occurrence and endpoint.
-/
theorem scanl_append (function : Beta → Alpha → Beta) (first second : List Alpha) (initial : Beta) :
    List.scanl function initial (first ++ second) = List.scanl function initial first ++
      (List.scanl function (first.foldl function initial) second).drop 1 := by
  induction first generalizing initial with
  | nil =>
      change List.scanl function initial second =
        List.scanl function initial [] ++ (List.scanl function initial second).drop 1
      rewrite [scanl_nil]
      cases second with
      | nil => rewrite [scanl_nil]; rfl
      | cons head remaining => rewrite [scanl_cons reverseAppend]; rfl
  | cons head remaining retained =>
      rewrite [List.cons_append, scanl_cons reverseAppend, scanl_cons reverseAppend]
      change initial :: List.scanl function (function initial head) (remaining ++ second) =
        initial :: (List.scanl function (function initial head) remaining ++
          (List.scanl function (remaining.foldl function (function initial head)) second).drop 1)
      exact congrArg (initial :: ·) (retained (function initial head))

/-- An original associative multiplication scan commutes with a retained constant left factor.

The original multiplication is an explicit operation. Its supplied
associativity law moves only that same constant through each original scan
step, without equating functions or changing the scan producer.
-/
theorem scanl_mul_left (multiply : Beta → Beta → Beta)
    (associative : ∀ first second third, multiply (multiply first second) third =
      multiply first (multiply second third)) (constant initial : Beta) (entries : List Beta) :
    List.scanl multiply (multiply constant initial) entries =
      (List.scanl multiply initial entries).map (multiply constant) := by
  induction entries generalizing initial with
  | nil => rewrite [scanl_nil, scanl_nil]; rfl
  | cons head remaining retained =>
      rewrite [scanl_cons reverseAppend, scanl_cons reverseAppend, List.map_cons, associative]
      exact congrArg (multiply constant initial :: ·) (retained (multiply initial head))

end

end Purelib.Data.List.Scan
