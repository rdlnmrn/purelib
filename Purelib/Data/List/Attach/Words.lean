module

public import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse

/-! Attached finite words keep their same predicate-bearing occurrences
through concatenation, mapping, reversal and bounded table readback. -/

public section

namespace Purelib.Data.List

universe u

variable {Alpha : Type u}

/-- Equal original spines have the same attached values with the supplied predicate certificates. -/
theorem attachWith_congr {predicate : Alpha → Prop} {first last : List Alpha}
    (same : first = last) (firstProof : ∀ value ∈ first, predicate value)
    (lastProof : ∀ value ∈ last, predicate value) :
    first.attachWith predicate firstProof = last.attachWith predicate lastProof := by
  cases same
  rfl

/-- Attaching a retained concatenation preserves its two original blocks and all occurrences. -/
theorem attachWith_append {predicate : Alpha → Prop} (first last : List Alpha)
    (certificate : ∀ value ∈ first ++ last, predicate value) :
    (first ++ last).attachWith predicate certificate =
      first.attachWith predicate (fun value member => certificate value
        ((Membership.mem_append (left := first) (right := last)).mpr (.inl member))) ++
      last.attachWith predicate (fun value member => certificate value
        ((Membership.mem_append (left := first) (right := last)).mpr (.inr member))) := by
  induction first with
  | nil => rfl
  | cons head tail previous =>
      exact congrArg (List.cons ⟨head, certificate head List.mem_cons_self⟩)
        (previous (fun value member => certificate value (List.mem_cons_of_mem head member)))

universe v

/-- Mapping attached values agrees with attaching their same ordered images.

The source and target predicates remain distinct. The supplied pointwise
predicate transport changes only erased proof fields, preserving every
mapped original value and repeated occurrence.
-/
theorem attachWith_map {Beta : Type v} {source : Alpha → Prop} {target : Beta → Prop}
    (values : List Alpha) (function : Alpha → Beta)
    (sourceProof : ∀ value ∈ values, source value)
    (targetProof : ∀ value ∈ values.map function, target value)
    (transport : ∀ value, source value → target (function value)) :
    (values.attachWith source sourceProof).map (fun value => (⟨function value.val,
      transport value.val value.property⟩ : {image // target image})) =
      (values.map function).attachWith target targetProof := by
  induction values with
  | nil => rfl
  | cons head tail previous =>
      exact congrArg (List.cons ⟨function head, transport head (sourceProof head List.mem_cons_self)⟩)
        (previous (fun value member => sourceProof value (List.mem_cons_of_mem head member))
          (fun value member => targetProof value (List.mem_cons_of_mem (function head) member)))

/-- Reversing a retained spine reverses the same predicate-bearing occurrences. -/
theorem attachWith_reverse {predicate : Alpha → Prop} (values : List Alpha)
    (certificate : ∀ value ∈ values, predicate value)
    (reverseCertificate : ∀ value ∈ values.reverse, predicate value) :
    values.reverse.attachWith predicate reverseCertificate = (values.attachWith predicate certificate).reverse := by
  induction values with
  | nil => rfl
  | cons head tail previous =>
      have shape := Reverse.reverse_cons head tail
      let joined := fun value (member : value ∈ tail.reverse ++ [head]) =>
        reverseCertificate value (Eq.mpr (congrArg (fun values => value ∈ values) shape) member)
      have split := (attachWith_congr shape reverseCertificate joined).trans
        (attachWith_append tail.reverse [head] joined)
      have kept := previous
        (fun value member => certificate value (List.mem_cons_of_mem head member))
        (fun value member => joined value
          ((Membership.mem_append (left := tail.reverse) (right := [head])).mpr (.inl member)))
      let attachedHead : {value // predicate value} := ⟨head, certificate head List.mem_cons_self⟩
      exact split.trans ((congrArg (fun initial : List {value // predicate value} => initial ++ [attachedHead])
        kept).trans (Reverse.reverse_cons attachedHead
          (tail.attachWith predicate (fun value member => certificate value (List.mem_cons_of_mem head member)))).symm)

/-- An attached retained list is its same original bounded occurrence table. -/
theorem attachWith_ofFn {predicate : Alpha → Prop} (values : List Alpha)
    (certificate : ∀ value ∈ values, predicate value) :
    values.attachWith predicate certificate = List.ofFn (fun index : Fin values.length =>
      ⟨values[index.val]'index.isLt, certificate _ (List.getElem_mem index.isLt)⟩) := by
  induction values with
  | nil => rfl
  | cons head tail previous =>
      let reading := fun index : Fin (head :: tail).length =>
        (⟨(head :: tail)[index.val]'index.isLt,
          certificate _ (List.getElem_mem index.isLt)⟩ : {value // predicate value})
      exact (congrArg (List.cons ⟨head, certificate head List.mem_cons_self⟩)
        (previous (fun value member => certificate value (List.mem_cons_of_mem head member)))).trans
          (OfFn.Basic.ofFn_succ (function := reading)).symm

end Purelib.Data.List

end
