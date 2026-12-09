module

import Init.Data.List.Basic

/-!
# Finite observations of tail-recursive list scan

Tail-recursive left scan over a finite list, together with constructive
length, indexing, concatenation, and left-factor equivariance laws.
-/

public section

namespace Purelib.Data.List.Scan

variable {Alpha : Type u} {Beta : Type v}

/-- Tail-recursive accumulator worker for left scan. -/
@[expose] def scanlGo (function : Beta → Alpha → Beta) : List Alpha → Beta → List Beta → List Beta
  | [], last, acc => last :: acc
  | head :: remaining, last, acc => scanlGo function remaining (function last head) (last :: acc)

/-- Tail-recursive left scan of a finite list from an initial accumulator. -/
@[expose] def scanl (function : Beta → Alpha → Beta) (initial : Beta) (entries : List Alpha) : List Beta :=
  (scanlGo function entries initial []).reverse

/-- The accumulator worker keeps its supplied suffix unchanged. -/
private theorem go_append (function : Beta → Alpha → Beta) :
    ∀ (entries : List Alpha) (initial : Beta) (suffix : List Beta),
      scanlGo function entries initial suffix =
        scanlGo function entries initial [] ++ suffix
  | [], _, _ => rfl
  | head :: remaining, initial, suffix => by
      change scanlGo function remaining (function initial head) (initial :: suffix) =
        scanlGo function remaining (function initial head) [initial] ++ suffix
      rewrite [go_append function remaining (function initial head) (initial :: suffix),
        go_append function remaining (function initial head) [initial]]
      exact (List.append_assoc _ [initial] suffix).symm

/-- Scanning the empty list retains exactly the supplied initial reading. -/
theorem scanl_nil (function : Beta → Alpha → Beta) (initial : Beta) :
    scanl function initial [] = [initial] := rfl

section

variable (reverseAppend : ∀ first second : List Beta,
  (first ++ second).reverse = second.reverse ++ first.reverse)
include reverseAppend

/-- Scanning a cons cell retains the current reading and scans the tail from the updated accumulator. -/
theorem scanl_cons (function : Beta → Alpha → Beta) (initial : Beta) (head : Alpha) (remaining : List Alpha) :
    scanl function initial (head :: remaining) =
      initial :: scanl function (function initial head) remaining := by
  change (scanlGo function remaining (function initial head) [initial]).reverse =
    initial :: (scanlGo function remaining (function initial head) []).reverse
  rewrite [go_append function remaining (function initial head) [initial], reverseAppend]
  rfl

/-- A scan retains one endpoint reading more than its finite input list. -/
theorem length_scanl (function : Beta → Alpha → Beta) : ∀ (entries : List Alpha) (initial : Beta),
    (scanl function initial entries).length = entries.length + 1
  | [], initial => by rewrite [scanl_nil]; rfl
  | head :: remaining, initial => by
      rewrite [scanl_cons reverseAppend, List.length_cons, length_scanl function remaining (function initial head)]
      rfl

/-- A bounded scan reading is the fold over the preceding prefix. -/
theorem getElem_scanl (function : Beta → Alpha → Beta) :
    ∀ (entries : List Alpha) (initial : Beta) (index : Nat)
      (bound : index < (scanl function initial entries).length),
      (scanl function initial entries)[index]'bound = (entries.take index).foldl function initial
  | [], initial, 0, bound => (getElem_congr (scanl_nil function initial) rfl bound).trans (Eq.refl _)
  | [], initial, index + 1, bound => by
      have length : (scanl function initial []).length = 1 := length_scanl reverseAppend function [] initial
      have impossible : index + 1 < 1 := length ▸ bound
      exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ impossible))
  | head :: remaining, initial, index, bound => by
      apply (getElem_congr (scanl_cons reverseAppend function initial head remaining) rfl bound).trans
      cases index with
      | zero => rfl
      | succ index =>
          have tailBound : index < (scanl function (function initial head) remaining).length := by
            rewrite [length_scanl reverseAppend] at bound ⊢
            exact Nat.lt_of_succ_lt_succ bound
          exact getElem_scanl function remaining (function initial head) index tailBound

/-- Scanning concatenated lists retains the first scan and the updated tail scan. -/
theorem scanl_append (function : Beta → Alpha → Beta) (first second : List Alpha) (initial : Beta) :
    scanl function initial (first ++ second) = scanl function initial first ++
      (scanl function (first.foldl function initial) second).drop 1 := by
  induction first generalizing initial with
  | nil =>
      change scanl function initial second =
        scanl function initial [] ++ (scanl function initial second).drop 1
      rewrite [scanl_nil]
      cases second with
      | nil => rewrite [scanl_nil]; rfl
      | cons head remaining => rewrite [scanl_cons reverseAppend]; rfl
  | cons head remaining retained =>
      rewrite [List.cons_append, scanl_cons reverseAppend, scanl_cons reverseAppend]
      change initial :: scanl function (function initial head) (remaining ++ second) =
        initial :: (scanl function (function initial head) remaining ++
          (scanl function (remaining.foldl function (function initial head)) second).drop 1)
      exact congrArg (initial :: ·) (retained (function initial head))

/-- An associative multiplication scan commutes with a constant left factor. -/
theorem scanl_mul_left (multiply : Beta → Beta → Beta)
    (associative : ∀ first second third, multiply (multiply first second) third =
      multiply first (multiply second third)) (constant initial : Beta) (entries : List Beta) :
    scanl multiply (multiply constant initial) entries =
      (scanl multiply initial entries).map (multiply constant) := by
  induction entries generalizing initial with
  | nil => rewrite [scanl_nil, scanl_nil]; rfl
  | cons head remaining retained =>
      rewrite [scanl_cons reverseAppend, scanl_cons reverseAppend, List.map_cons, associative]
      exact congrArg (multiply constant initial :: ·) (retained (multiply initial head))

end

end Purelib.Data.List.Scan
