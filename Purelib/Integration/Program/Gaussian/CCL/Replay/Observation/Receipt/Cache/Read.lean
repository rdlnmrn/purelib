module
public import Purelib.Data.List.Membership
public import Purelib.Data.List.Append

public import Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt
public import Purelib.Computation.Query.Program.Certified.Cache

/-!
# Finite cached acquisition of authenticated model receipts

Each successful model occurrence retains its actual indexed receipt, including
cache hits. The receipt source is the original source of the retained cached
program; its checked view keeps that ownership without copying either owner.
Wrong operations and wrong indices retain the bank at the failed request.
-/

public section

namespace Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache

open Purelib.Computation.Query
open Purelib.CCL.Progressive.IntegrationReplay
open Purelib.Integration.Program.Gaussian
open Purelib.Data.List

variable {Item : Type} {program : CachedProgram}

/-- A failed original model request retaining its actual bank and any rejected receipt. -/
abbrev Invalid (source : Source program Item) :=
  Program.Certified.Cache.Failure source.val

/-- The actual receipt bank at an invalid model request. -/
@[expose] def Invalid.bank {source : Source program Item} : Invalid source → List Item
  | .operation _ bank => bank
  | .index _ _ bank _ => bank

set_option genInjectivity false in
/-- An actual indexed model receipt and the bank retained after acquiring it.

The receipt belongs to the original cached program and requested index. The
returned bank contains it and preserves the complete caller bank as a tail. -/
structure Acquired (source : Source program Item) (initial : List Item) (index : Nat) where
  /-- The actual retained or newly returned receipt. -/ receipt : Item
  /-- The receipt carries the requested original index. -/ index_eq : source.val.index receipt = index
  /-- The actual bank after this single request. -/ bank : List Item
  /-- The original bank is preserved as the returned bank's tail. -/ retained_bank :
    ∃ added, bank = added ++ initial
  /-- The returned receipt is retained in that bank. -/ member : receipt ∈ bank

/-- Acquire one original model receipt, forwarding only a cache miss.

The supplied callback retains its actual exchanges. Wrong operations and
wrong-index receipts retain the existing typed failure and the bank at the
failed occurrence; successful misses prepend the returned receipt. -/
@[expose] def acquireRecordedUsing
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (source : Source program Item) (bank : List Item)
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (index : Nat) :
    CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
      (Except {failure : Invalid source // failure.bank = bank} (Acquired source bank index)) :=
  match Program.Certified.Cache.find source.val index bank with
  | some found => CheckedRecording.pure (.ok ⟨found.val, found.property.1, bank, ⟨[], rfl⟩, found.property.2⟩)
  | none => CheckedRecording.map (fun reply => match reply with
      | none => .error ⟨.operation index bank, rfl⟩
      | some receipt =>
          if same : source.val.index receipt = index then
            .ok ⟨receipt, same, receipt :: bank, ⟨[receipt], rfl⟩, List.Mem.head bank⟩
          else .error ⟨.index index receipt bank same, rfl⟩) (forward index)

/-- A retained bank hit is returned without invoking the forwarding callback. -/
theorem acquireRecordedUsing_hit
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (source : Source program Item) (bank : List Item)
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (index : Nat) (found : {receipt : Item // source.val.index receipt = index ∧ receipt ∈ bank})
    (hit : Program.Certified.Cache.find source.val index bank = some found)
    (oracle : OuterQuery → OuterReply) :
    ((acquireRecordedUsing source bank forward index).run oracle).value =
      .ok ⟨.ok ⟨found.val, found.property.1, bank, ⟨[], rfl⟩, found.property.2⟩, []⟩ ∧
    ((acquireRecordedUsing source bank forward index).run oracle).trace = [] := by
  unfold acquireRecordedUsing
  rw [hit]
  exact ⟨rfl, rfl⟩

set_option genInjectivity false in
/-- The actual bank, model occurrences and forwarded exchanges of an adaptive replay.

The initial bank remains a tail of the current bank. Every successful
occurrence carries its requested index and its actual receipt remains in the
current bank, including occurrences served from the cache. -/
structure ReadState (source : Source program Item) (initial : List Item)
    (InnerQuery InnerReply : Type) where
  /-- The receipt bank available to the next model request. -/ bank : List Item
  /-- Every successful model occurrence, including cache hits and repeated indices. -/ occurrences :
    Basic.Trace Nat Item
  /-- Actual forwarded exchanges, which occur only on cache misses. -/ exchanges : Basic.Trace InnerQuery InnerReply
  /-- The caller's original bank remains a tail of the actual current bank. -/ retained_bank :
    ∃ added, bank = added ++ initial
  /-- Each successful occurrence has its requested index and remains in the actual bank. -/ occurrence_valid :
    ∀ entry ∈ occurrences, source.val.index entry.reply = entry.query ∧ entry.reply ∈ bank

/-- Begin an adaptive replay with the original bank and no recorded occurrences or exchanges. -/
@[expose] def ReadState.start
    {InnerQuery InnerReply : Type} (source : Source program Item)
    (initial : List Item) : ReadState source initial InnerQuery InnerReply :=
  ⟨initial, [], [], ⟨[], rfl⟩, by intro entry member; nomatch member⟩

/-- Retain one actual acquired receipt and the resulting ordered forwarded exchanges.

The acquired bank keeps the previous bank as a tail, so it also retains the
original bank and every earlier occurrence. The new occurrence uses the
actual acquired receipt and its checked request index. -/
@[expose] def ReadState.recordAcquired
    {InnerQuery InnerReply : Type} {source : Source program Item}
    {initial : List Item} (state : ReadState source initial InnerQuery InnerReply)
    (index : Nat) (acquired : Acquired source state.bank index) (exchanges : Basic.Trace InnerQuery InnerReply) :
    ReadState source initial InnerQuery InnerReply := by
  refine ⟨acquired.bank, state.occurrences ++ [⟨index, acquired.receipt⟩], exchanges, ?_, ?_⟩
  · obtain ⟨added, acquiredBank⟩ := acquired.retained_bank
    obtain ⟨earlier, originalBank⟩ := state.retained_bank
    refine ⟨added ++ earlier, ?_⟩
    rw [acquiredBank, originalBank, Append.append_assoc]
  · intro entry present
    cases Membership.mem_append.mp present with
    | inl earlier =>
        obtain ⟨same, member⟩ := state.occurrence_valid entry earlier
        refine ⟨same, ?_⟩
        obtain ⟨added, acquiredBank⟩ := acquired.retained_bank
        rw [acquiredBank]
        exact Membership.mem_append.mpr (Or.inr member)
    | inr latest =>
        have same := Membership.mem_singleton.mp latest
        cases same
        exact ⟨acquired.index_eq, acquired.member⟩

/-- A later read state retains the earlier bank and extends both ordered logs. -/
@[expose] def ReadState.Extends
    {source : Source program Item} {initial : List Item}
    {InnerQuery InnerReply : Type} (before after : ReadState source initial InnerQuery InnerReply) : Prop :=
  (∃ added, after.bank = added ++ before.bank) ∧
    (∃ added, after.occurrences = before.occurrences ++ added) ∧
    ∃ added, after.exchanges = before.exchanges ++ added

/-- A read state retains its own bank and logs. -/
theorem ReadState.Extends.refl
    {source : Source program Item} {initial : List Item}
    {InnerQuery InnerReply : Type} (state : ReadState source initial InnerQuery InnerReply) : state.Extends state :=
  ⟨⟨[], rfl⟩, ⟨[], (Append.append_nil _).symm⟩, ⟨[], (Append.append_nil _).symm⟩⟩

/-- Successive read-state extensions retain the complete earlier bank and ordered logs. -/
theorem ReadState.Extends.trans
    {source : Source program Item} {initial : List Item}
    {InnerQuery InnerReply : Type} {first middle last : ReadState source initial InnerQuery InnerReply}
    (before : first.Extends middle) (after : middle.Extends last) : first.Extends last := by
  obtain ⟨⟨firstBank, firstBankEq⟩, ⟨firstOccurrences, firstOccurrencesEq⟩,
    ⟨firstExchanges, firstExchangesEq⟩⟩ := before
  obtain ⟨⟨lastBank, lastBankEq⟩, ⟨lastOccurrences, lastOccurrencesEq⟩,
    ⟨lastExchanges, lastExchangesEq⟩⟩ := after
  refine ⟨⟨lastBank ++ firstBank, ?_⟩, ⟨firstOccurrences ++ lastOccurrences, ?_⟩,
    ⟨firstExchanges ++ lastExchanges, ?_⟩⟩
  · rw [lastBankEq, firstBankEq, Append.append_assoc]
  · rw [lastOccurrencesEq, firstOccurrencesEq, Append.append_assoc]
  · rw [lastExchangesEq, firstExchangesEq, Append.append_assoc]

/-- Every receipt in an earlier bank remains in an extended bank. -/
theorem ReadState.Extends.bank_mem
    {source : Source program Item} {initial : List Item}
    {InnerQuery InnerReply : Type} {first last : ReadState source initial InnerQuery InnerReply}
    (extension : first.Extends last) {receipt : Item} (member : receipt ∈ first.bank) :
    receipt ∈ last.bank := by
  obtain ⟨⟨added, bankEq⟩, _, _⟩ := extension
  rw [bankEq]
  exact Membership.mem_append.mpr (Or.inr member)

/-- The ordered earlier occurrences are a prefix of an extended state's occurrences. -/
theorem ReadState.Extends.occurrences
    {source : Source program Item} {initial : List Item}
    {InnerQuery InnerReply : Type} {first last : ReadState source initial InnerQuery InnerReply}
    (extension : first.Extends last) : ∃ added, last.occurrences = first.occurrences ++ added :=
  extension.2.1

/-- The ordered earlier exchanges are a prefix of an extended state's exchanges. -/
theorem ReadState.Extends.exchanges
    {source : Source program Item} {initial : List Item}
    {InnerQuery InnerReply : Type} {first last : ReadState source initial InnerQuery InnerReply}
    (extension : first.Extends last) : ∃ added, last.exchanges = first.exchanges ++ added :=
  extension.2.2

set_option genInjectivity false in
/-- An adaptive model read failure with the state retained at that boundary. -/
inductive ReadFailure
    (source : Source program Item) (initial : List Item)
    (InnerQuery InnerReply Error : Type) where
  /-- Forwarding failed before a successful inner exchange was returned. -/ | transport
      (error : Error) (state : ReadState source initial InnerQuery InnerReply)
  /-- An actual model reply was missing or carried a wrong original index. -/ | invalid
      (failure : Invalid source) (state : ReadState source initial InnerQuery InnerReply)
      (bank_eq : failure.bank = state.bank)

/-- Interpret the actual acquisition result, retaining its receipt, bank and exchanges. -/
@[expose] def readRecordedResult
    {InnerQuery InnerReply Error : Type} (source : Source program Item)
    {initial : List Item} (index : Nat) (state : ReadState source initial InnerQuery InnerReply)
    (result : Except Error (Basic.Execution InnerQuery InnerReply
      (Except {failure : Invalid source // failure.bank = state.bank} (Acquired source state.bank index)))) :
    Except (ReadFailure source initial InnerQuery InnerReply Error)
      (Cached.Basic.CachedModel × ReadState source initial InnerQuery InnerReply) :=
  match result with
  | .error error => .error (.transport error state)
  | .ok execution =>
      let observed := { state with exchanges := state.exchanges ++ execution.trace }
      match execution.value with
      | .error failure => .error (.invalid failure.val observed failure.property)
      | .ok acquired =>
          .ok (source.val.model acquired.receipt, state.recordAcquired index acquired observed.exchanges)

/-- A successful acquisition records its actual indexed receipt and returns its original stage.

The actual earlier bank remains a tail, and the callback's exchanges extend
the earlier ordered exchanges. -/
theorem readRecordedResult_success
    {InnerQuery InnerReply Error : Type} (source : Source program Item)
    {initial : List Item} (index : Nat) (state : ReadState source initial InnerQuery InnerReply)
    (result : Except Error (Basic.Execution InnerQuery InnerReply
      (Except {failure : Invalid source // failure.bank = state.bank} (Acquired source state.bank index))))
    (model : Cached.Basic.CachedModel) (next : ReadState source initial InnerQuery InnerReply)
    (success : readRecordedResult source index state result = .ok (model, next)) :
    ∃ receipt : Item, source.val.index receipt = index ∧ source.val.model receipt = model ∧ receipt ∈ next.bank ∧
      next.occurrences = state.occurrences ++ [⟨index, receipt⟩] ∧ model = program.stage index ∧
      (∃ added, next.bank = added ++ state.bank) ∧
      ∃ exchanges, next.exchanges = state.exchanges ++ exchanges := by
  cases result with
  | error error => cases success
  | ok execution =>
      cases value : execution.value with
      | error failure =>
          simp only [readRecordedResult, value] at success
          cases success
      | ok acquired =>
          simp only [readRecordedResult, value] at success
          cases Except.ok.inj success
          exact ⟨acquired.receipt, acquired.index_eq, rfl, acquired.member, rfl,
            (source.val.model_eq acquired.receipt).trans
              ((congrArg source.val.stage acquired.index_eq).trans
                (congrArg (fun stage => stage index) source.property)),
            acquired.retained_bank, execution.trace, rfl⟩

/-- Read one model and update the actual bank and both ordered occurrence logs.

The callback's successful inner exchanges are retained on both valid and
invalid replies. A transport failure retains the incoming state, while its
outer protocol retains the attempted transport trace. -/
@[expose] def readRecordedUsing
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (source : Source program Item) {initial : List Item}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (index : Nat) (state : ReadState source initial InnerQuery InnerReply) :
    Protocol OuterQuery OuterReply
      (Except (ReadFailure source initial InnerQuery InnerReply Error)
        (Cached.Basic.CachedModel × ReadState source initial InnerQuery InnerReply)) :=
  Protocol.map (readRecordedResult source index state)
    (acquireRecordedUsing source state.bank forward index)

/-- A successful run returns the original stage, receipt and extended bank and exchange log. -/
theorem readRecordedUsing_run_success
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (source : Source program Item) {initial : List Item}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (index : Nat) (state : ReadState source initial InnerQuery InnerReply) (oracle : OuterQuery → OuterReply)
    (model : Cached.Basic.CachedModel) (next : ReadState source initial InnerQuery InnerReply)
    (success : ((readRecordedUsing source forward index state).run oracle).value = .ok (model, next)) :
    ∃ receipt : Item, source.val.index receipt = index ∧ source.val.model receipt = model ∧ receipt ∈ next.bank ∧
      next.occurrences = state.occurrences ++ [⟨index, receipt⟩] ∧ model = program.stage index ∧
      (∃ added, next.bank = added ++ state.bank) ∧
      ∃ exchanges, next.exchanges = state.exchanges ++ exchanges := by
  rw [readRecordedUsing, Protocol.map_run_value] at success
  exact readRecordedResult_success source index state _ model next success

/-- A successful replay returns the original stage, receipt and extended bank and exchange log. -/
theorem readRecordedUsing_replay_success
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (source : Source program Item) {initial : List Item}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (index : Nat) (state : ReadState source initial InnerQuery InnerReply)
    (input rest : Basic.Trace OuterQuery OuterReply) (model : Cached.Basic.CachedModel)
    (next : ReadState source initial InnerQuery InnerReply)
    (success : (readRecordedUsing source forward index state).replay input = .ok (.ok (model, next), rest)) :
    ∃ receipt : Item, source.val.index receipt = index ∧ source.val.model receipt = model ∧ receipt ∈ next.bank ∧
      next.occurrences = state.occurrences ++ [⟨index, receipt⟩] ∧ model = program.stage index ∧
      (∃ added, next.bank = added ++ state.bank) ∧
      ∃ exchanges, next.exchanges = state.exchanges ++ exchanges := by
  simp only [readRecordedUsing, Protocol.map, Protocol.bind, Protocol.pure] at success
  cases replay : (acquireRecordedUsing source state.bank forward index).replay input with
  | error error => rw [replay] at success; cases success
  | ok pair =>
      cases pair with
      | mk result remaining =>
          rw [replay] at success
          have decoded := congrArg Prod.fst (Except.ok.inj success)
          exact readRecordedResult_success source index state result model next decoded

/-- Correct-index replies make acquisition succeed without requiring receipt uniqueness.

A cache hit returns its actual retained receipt. On a miss, the supplied
answer contract identifies the receipt and exchanges returned by that call. -/
theorem acquireRecordedUsing_run_total
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (source : Source program Item) (bank : List Item)
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (oracle : OuterQuery → OuterReply) (index : Nat)
    (answer : Program.Certified.Cache.find source.val index bank = none →
      ∃ receipt trace, source.val.index receipt = index ∧
        ((forward index).run oracle).value = .ok ⟨some receipt, trace⟩) :
    ∃ acquired trace, ((acquireRecordedUsing source bank forward index).run oracle).value =
      .ok ⟨.ok acquired, trace⟩ := by
  cases found : Program.Certified.Cache.find source.val index bank with
  | some receipt =>
      refine ⟨⟨receipt.val, receipt.property.1, bank, ⟨[], rfl⟩, receipt.property.2⟩, [], ?_⟩
      exact (acquireRecordedUsing_hit source bank forward index receipt found oracle).1
  | none =>
      obtain ⟨receipt, trace, same, returned⟩ := answer found
      refine ⟨⟨receipt, same, receipt :: bank, ⟨[receipt], rfl⟩, List.Mem.head bank⟩, trace, ?_⟩
      unfold acquireRecordedUsing
      rw [found, CheckedRecording.map_run_value, returned]
      dsimp only
      rw [dite_eq_left same]

/-- Correct-index supplied answers complete one finite read with its actual returned state.

The existential result comes from the same acquisition execution. Cached
receipts need not be identical to any particular representative at that index. -/
theorem readRecordedUsing_run_total
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (source : Source program Item) {initial : List Item}
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (oracle : OuterQuery → OuterReply) (index : Nat) (state : ReadState source initial InnerQuery InnerReply)
    (answer : ∃ receipt trace, source.val.index receipt = index ∧
      ((forward index).run oracle).value = .ok ⟨some receipt, trace⟩) :
    ∃ model next, ((readRecordedUsing source forward index state).run oracle).value = .ok (model, next) := by
  obtain ⟨acquired, trace, returned⟩ := acquireRecordedUsing_run_total source state.bank forward oracle index
    (fun _ => answer)
  refine ⟨source.val.model acquired.receipt, state.recordAcquired index acquired (state.exchanges ++ trace), ?_⟩
  rw [readRecordedUsing, Protocol.map_run_value, returned]
  rfl

/-- A missing model operation retains the exact bank at the failed request. -/
theorem acquireRecordedUsing_operation
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (source : Source program Item) (bank : List Item)
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (oracle : OuterQuery → OuterReply) (index : Nat)
    (missing : Program.Certified.Cache.find source.val index bank = none)
    (trace : Basic.Trace InnerQuery InnerReply) (returned : ((forward index).run oracle).value = .ok ⟨none, trace⟩) :
    ((acquireRecordedUsing source bank forward index).run oracle).value =
      .ok ⟨.error ⟨.operation index bank, rfl⟩, trace⟩ := by
  unfold acquireRecordedUsing
  rw [missing, CheckedRecording.map_run_value, returned]

/-- A wrong-index receipt remains in the failure with the unchanged current bank. -/
theorem acquireRecordedUsing_index
    {OuterQuery OuterReply InnerQuery InnerReply Error : Type}
    (source : Source program Item) (bank : List Item)
    (forward : Nat → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error (Option Item))
    (oracle : OuterQuery → OuterReply) (index : Nat)
    (missing : Program.Certified.Cache.find source.val index bank = none)
    (receipt : Item) (different : source.val.index receipt ≠ index) (trace : Basic.Trace InnerQuery InnerReply)
    (returned : ((forward index).run oracle).value = .ok ⟨some receipt, trace⟩) :
    ((acquireRecordedUsing source bank forward index).run oracle).value =
      .ok ⟨.error ⟨.index index receipt bank different, rfl⟩, trace⟩ := by
  unfold acquireRecordedUsing
  rw [missing, CheckedRecording.map_run_value, returned]
  dsimp only
  rw [dite_eq_right different]

end Purelib.Integration.Program.Gaussian.CCL.Replay.Observation.Receipt.Cache

end
