module

public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse

/-! Finite transport words compose their retained bijections in traversal
order. Pointwise agreement and reversing every original step preserve the
complete forward and inverse actions without equating functions. -/

public section

namespace Purelib.Data.Fin.Bijection

open Purelib.Data.List

universe u v

variable {count : Nat} {Item : Type u} {Other : Type v}

/-- Compose the retained finite bijections of an ordered word in its original traversal order. -/
@[expose] def along (step : Item → Bijection count count) : List Item → Bijection count count
  | [] => identity count
  | head :: tail => comp (along step tail) (step head)

/-- Concatenating transport words composes their actual retained forward actions in traversal order. -/
theorem along_append (step : Item → Bijection count count) (first last : List Item) (label : Fin count) :
    (along step (first ++ last)).forward label =
      (along step last).forward ((along step first).forward label) := by
  induction first generalizing label with
  | nil => rfl
  | cons head tail ih => exact ih ((step head).forward label)

/-- Concatenating transport words applies their retained inverse actions in reverse traversal order. -/
theorem along_append_backward (step : Item → Bijection count count) (first last : List Item) (label : Fin count) :
    (along step (first ++ last)).backward label =
      (along step first).backward ((along step last).backward label) := by
  induction first generalizing label with
  | nil => rfl
  | cons head tail ih => exact congrArg (step head).backward (ih label)

/-- Pointwise agreement at every retained original occurrence preserves the complete word action. -/
theorem along_congr (first last : Item → Bijection count count) (items : List Item)
    (same : ∀ item ∈ items, ∀ label, (first item).forward label = (last item).forward label) (label : Fin count) :
    (along first items).forward label = (along last items).forward label := by
  induction items generalizing label with
  | nil => rfl
  | cons head tail ih =>
      change (along first tail).forward ((first head).forward label) =
        (along last tail).forward ((last head).forward label)
      exact (ih (fun item member => same item (List.mem_cons_of_mem _ member)) ((first head).forward label)).trans
        (congrArg (along last tail).forward (same head List.mem_cons_self label))

/-- Mapping the original transport occurrences retains the same complete action through their original step readings. -/
theorem along_map (step : Other → Bijection count count) (transform : Item → Other)
    (items : List Item) (label : Fin count) :
    (along step (items.map transform)).forward label =
      (along (fun item => step (transform item)) items).forward label := by
  induction items generalizing label with
  | nil => rfl
  | cons head tail ih => exact ih ((step (transform head)).forward label)

/-- Reversing the original occurrence order and every step gives the same complete retained inverse action. -/
theorem along_reverse_map (step : Item → Bijection count count) (reverse : Item → Item) (items : List Item)
    (opposite : ∀ item ∈ items, ∀ label, (step (reverse item)).forward label = (step item).backward label)
    (label : Fin count) :
    (along step (items.reverse.map reverse)).forward label = (along step items).backward label := by
  induction items generalizing label with
  | nil => rfl
  | cons head tail ih =>
      rewrite [Reverse.reverse_cons, Map.map_append, List.map_singleton, along_append]
      change (step (reverse head)).forward ((along step (tail.reverse.map reverse)).forward label) =
        (step head).backward ((along step tail).backward label)
      rewrite [ih (fun item member => opposite item (List.mem_cons_of_mem _ member)),
        opposite head List.mem_cons_self]
      rfl

/-- A finite word carries a supplied index spine to its original final index.

Each transition applies the actual retained bijection at its bounded
position. The structural fold follows the same List.ofFn enumeration,
without changing the word or equating its indexing functions.
-/
theorem along_ofFn_forward {steps : Nat} (step : Fin steps → Bijection count count)
    (labels : Fin (steps + 1) → Fin count)
    (transition : ∀ index : Fin steps,
      (step index).forward (labels index.castSucc) = labels index.succ) :
    (along id (List.ofFn step)).forward (labels 0) = labels (Fin.last steps) := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
      rewrite [OfFn.Basic.ofFn_succ]
      change (along id (List.ofFn fun index : Fin steps => step index.succ)).forward
        ((step 0).forward (labels 0)) = labels (Fin.last (steps + 1))
      have zeroCast : (0 : Fin (steps + 1)).castSucc = (0 : Fin (steps + 1 + 1)) := by
        apply Fin.ext
        rfl
      have first := (congrArg (step 0).forward (congrArg labels zeroCast)).symm.trans
        (transition (0 : Fin (steps + 1)))
      exact (congrArg (along id (List.ofFn fun index : Fin steps => step index.succ)).forward first).trans
        (inductionHypothesis (fun index => step index.succ)
          (fun index => labels index.succ) (fun index => transition index.succ))

end Purelib.Data.Fin.Bijection
