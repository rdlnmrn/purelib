module

public import Purelib.Computation.Query.Program.Certified

/-! Indexed receipt execution with an original-owner bank. -/

public section

namespace Purelib.Computation.Query.Program.Certified.Cache

variable {Model Receipt Value : Type}

set_option genInjectivity false in
/-- A missing or wrong-index reply with the actual saved bank at the failed request. -/
inductive Failure (source : Source Model Receipt) where
  /-- The requested model operation received no receipt. -/ | operation (requested : Nat) (bank : List Receipt)
  /-- The actual returned receipt reported a different original index. -/ | index
      (requested : Nat) (receipt : Receipt) (bank : List Receipt) (different : source.index receipt ≠ requested)

set_option genInjectivity false in
/-- The complete original receipt execution and the actual updated receipt bank. -/
structure Completed (source : Source Model Receipt) (initial : List Receipt) (original : Protocol Nat Model Value) where
  /-- Every original model occurrence with its actual reused or newly returned receipt. -/ execution :
    Execution source original
  /-- The actual retained bank after this request. -/ bank : List Receipt
  /-- The caller's exact original bank remains the tail of the returned bank. -/ retained :
    ∃ added, bank = added ++ initial
  /-- Every original receipt occurrence is retained in the returned bank. -/ contains :
    ∀ exchange ∈ execution.val.trace, exchange.reply ∈ bank

/-- Find the first retained actual receipt for the original stage index. -/
@[expose] def find (source : Source Model Receipt) (index : Nat) :
    (bank : List Receipt) → Option {receipt : Receipt // source.index receipt = index ∧ receipt ∈ bank}
  | [] => none
  | receipt :: rest =>
      if same : source.index receipt = index then some ⟨receipt, same, List.Mem.head rest⟩
      else match find source index rest with
        | none => none
        | some found => some ⟨found.val, found.property.1, List.Mem.tail receipt found.property.2⟩

/-- Every original input receipt remains in the actual returned bank. -/
theorem Completed.retains {source : Source Model Receipt} {initial : List Receipt}
    {original : Protocol Nat Model Value} (result : Completed source initial original) {receipt : Receipt}
    (member : receipt ∈ initial) : receipt ∈ result.bank := by
  obtain ⟨added, same⟩ := result.retained
  rw [same]
  exact List.mem_append_right added member

/-- A matching receipt at the head of the bank is reused exactly. -/
theorem find_head (source : Source Model Receipt) (index : Nat) (receipt : Receipt)
    (bank : List Receipt) (same : source.index receipt = index) :
    find source index (receipt :: bank) = some ⟨receipt, same, List.Mem.head bank⟩ := by
  unfold find
  rw [dite_eq_left same]

/-- A bank containing a receipt for this index has an actual successful lookup. -/
theorem find_of_member (source : Source Model Receipt) (index : Nat) (bank : List Receipt)
    (receipt : Receipt) (member : receipt ∈ bank) (same : source.index receipt = index) :
    ∃ found, find source index bank = some found := by
  induction bank with
  | nil => cases member
  | cons head tail ih =>
      by_cases headSame : source.index head = index
      · exact ⟨⟨head, headSame, List.Mem.head tail⟩, find_head source index head tail headSame⟩
      · have inTail : receipt ∈ tail := by
          cases member with
          | head => exact False.elim (headSame same)
          | tail _ inTail => exact inTail
        obtain ⟨found, foundEq⟩ := ih inTail
        refine ⟨⟨found.val, found.property.1, List.Mem.tail head found.property.2⟩, ?_⟩
        change ((if headSame : source.index head = index then
          some ⟨head, headSame, List.Mem.head tail⟩
        else match find source index tail with
          | none => none
          | some found => some ⟨found.val, found.property.1, List.Mem.tail head found.property.2⟩) :
            Option {receipt : Receipt // source.index receipt = index ∧ receipt ∈ head :: tail}) = _
        rw [dite_eq_right headSame, foundEq]

end Purelib.Computation.Query.Program.Certified.Cache

end
