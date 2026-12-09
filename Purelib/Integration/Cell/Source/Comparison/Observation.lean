module
public import Purelib.Data.List.Attach
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
public import Purelib.Integration.Cell.Source.Comparison.Weights
public import Purelib.Computation.Query.Boundary
import Purelib.Computation.Query.Basic
public import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing exact source comparisons

Two original source owners and their finite frontiers are fixed inputs. Each
common child reuses its actual parent point at a matching tag and otherwise
requests that owner's exact rational reading. Returned readings construct the
same indexed common refinement that pays for the integral-answer comparison.
-/

public section

namespace Purelib.Integration.SourceFrontier.Comparison.Observation

open Purelib.Computation.Query
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Integration.Partition

/-- A rational reading requested from one of two original source owners. -/
abbrev Query := Sum Fraction.Rational Fraction.Rational

/-- A reply belongs to one of the two original source owners. -/
abbrev Reply (leftSource rightSource : Fraction.Rational → Fraction.Rational) :=
  Sum (SourcePoint leftSource) (SourcePoint rightSource)

set_option genInjectivity false in
/-- An exact common-point request was answered by the wrong owner or with the wrong tag. -/
inductive Failure where
  /-- The response belongs to the other original source owner. -/ | owner (requested : Query)
  /-- The response's tag differs from the requested rational point. -/ | tag
      (requested : Query) (reported : Fraction.Rational) (different : reported ≠ requested.elim id id)

constructive_injectivity Failure

/-- Read the specified original source at an arbitrary rational tag. -/
@[expose] def originalPoint (source : Fraction.Rational → Fraction.Rational) (point : Fraction.Rational) :
    SourcePoint source :=
  SourcePoint.observe source ⟨point, point⟩ point le_rfl le_rfl

/-- The two original owners answer their own displayed requests. -/
@[expose] def originalReply (leftSource rightSource : Fraction.Rational → Fraction.Rational) :
    Query → Reply leftSource rightSource
  | .inl point => .inl (originalPoint leftSource point)
  | .inr point => .inr (originalPoint rightSource point)

/-- An exact reading certified as the original parent point's actual read operation. -/
abbrev Reading {source : Fraction.Rational → Fraction.Rational} (retained : SourcePoint source)
    (point : Fraction.Rational) := {value : Fraction.Rational // value = retained.readAt point}

/-- Check one returned reading against its original owner and requested tag. -/
@[expose] def readReply {source : Fraction.Rational → Fraction.Rational} {R : Type}
    (retained : SourcePoint source) (point : Fraction.Rational) (question : Query)
    (questionPoint : question.elim id id = point) (decode : R → Option (SourcePoint source))
    (response : R) : Except Failure (Reading retained point) :=
  match decode response with
  | none => .error (.owner question)
  | some reply =>
      if sameTag : reply.point = point then
        .ok ⟨reply.reading, (reply.reading_eq.trans (congrArg source sameTag)).trans
          (retained.readAt_eq point).symm⟩
      else .error (.tag question reply.point (by rw [questionPoint]; exact sameTag))

/-- Read one parent through a supplied finite checked request handler.

The result retains the original inner request and actual reply when the
handler succeeds. A saved parent reading issues no request; a handler failure
remains distinct from an owner or tag failure in the completed inner run. -/
@[expose] def readPointWith {source : Fraction.Rational → Fraction.Rational} {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (retained : SourcePoint source) (point : Fraction.Rational) (question : Query)
    (questionPoint : question.elim id id = point) (decode : R → Option (SourcePoint source)) :
    Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Query R (Except Failure (Reading retained point)))) :=
  match retained.savedReading point with
  | some reading => .pure (.ok ⟨.ok ⟨reading.val,
      reading.property.trans (retained.readAt_eq point).symm⟩, []⟩)
  | none => (handler question).map fun returned => returned.map fun response =>
      ⟨readReply retained point question questionPoint decode response, [⟨question, response⟩]⟩

/-- A rejected response is the only exchange of a completed point reading.

The returned failure identifies the original question. Saved readings have no
exchange, and a handler failure does not produce a completed inner execution. -/
theorem readPointWith_rejected {source : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (retained : SourcePoint source) (point : Fraction.Rational) (question : Query)
    (questionPoint : question.elim id id = point) (decode : R → Option (SourcePoint source))
    (oracle : OuterQuestion → OuterReply)
    (execution : Basic.Execution Query R (Except Failure (Reading retained point)))
    (returned : ((readPointWith handler retained point question questionPoint decode).run oracle).value =
      .ok execution)
    (exchange : Basic.Exchange Query R) (member : exchange ∈ execution.trace)
    (rejected : decode exchange.reply = none) :
    execution.trace = [exchange] ∧ execution.value = .error (.owner exchange.query) := by
  cases saved : retained.savedReading point with
  | some reading =>
      simp only [readPointWith, saved] at returned
      cases returned
      cases member
  | none =>
      simp only [readPointWith, saved, Protocol.map_run_value] at returned
      cases handled : ((handler question).run oracle).value with
      | error failure =>
          rw [handled] at returned
          cases returned
      | ok response =>
          rw [handled] at returned
          cases returned
          cases member with
          | head =>
              change decode response = none at rejected
              constructor
              · rfl
              · dsimp only
                unfold readReply
                rw [rejected]
          | tail _ later => cases later

/-- A same-owner, same-tag reply gives the original parent's exact reading.

The handler may return an actual cached point. Its owner is fixed by `decode`
and its tag is checked against the original request; neither the point nor
the handler is reconstructed by this claim. -/
theorem readPointWith_answer {source : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (retained : SourcePoint source) (point : Fraction.Rational) (question : Query)
    (questionPoint : question.elim id id = point) (decode : R → Option (SourcePoint source))
    (oracle : OuterQuestion → OuterReply) (reply : R) (actual : SourcePoint source)
    (returned : ((handler question).run oracle).value = .ok reply)
    (decoded : decode reply = some actual) (sameTag : actual.point = point) :
    ((readPointWith handler retained point question questionPoint decode).run oracle).value.map
      (fun execution => execution.value) = .ok (.ok ⟨retained.readAt point, rfl⟩) := by
  unfold readPointWith
  cases found : retained.savedReading point with
  | some reading =>
      apply congrArg Except.ok
      apply congrArg Except.ok
      apply Subtype.ext
      exact reading.property.trans (retained.readAt_eq point).symm
  | none =>
      rw [Protocol.map_run_value, returned]
      change Except.ok (readReply retained point question questionPoint decode reply) = _
      unfold readReply
      rw [decoded]
      dsimp only
      rw [dite_eq_left sameTag]
      apply congrArg Except.ok
      apply congrArg Except.ok
      apply Subtype.ext
      exact (actual.reading_eq.trans (congrArg source sameTag)).trans
        (retained.readAt_eq point).symm

/-- A handler returning the original point gives the original parent's exact reading.

The claim is conditional on this actual handler execution; a saved parent
reading remains sufficient without executing the handler. -/
theorem readPointWith_original {source : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (retained : SourcePoint source) (point : Fraction.Rational) (question : Query)
    (questionPoint : question.elim id id = point) (decode : R → Option (SourcePoint source))
    (oracle : OuterQuestion → OuterReply) (reply : R)
    (returned : ((handler question).run oracle).value = .ok reply)
    (decoded : decode reply = some (originalPoint source point)) :
    ((readPointWith handler retained point question questionPoint decode).run oracle).value.map
      (fun execution => execution.value) = .ok (.ok ⟨retained.readAt point, rfl⟩) := by
  exact readPointWith_answer handler retained point question questionPoint decode oracle reply
    (originalPoint source point) returned decoded rfl

/-- Read both original parents through a finite handler with a partial reply projection.

The left reading is consumed before the right. The projection selects each
response's original owner while the execution retains the complete payload.
A missing projection, rejected left reading or failed handler stops immediately. -/
@[expose] def readPairUsing {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourcePoint leftSource) (right : SourcePoint rightSource) (point : Fraction.Rational) :
    Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Query R
        (Except Failure (ReadingPair left right point)))) :=
  (readPointWith handler left point (.inl point) rfl (fun response => (project response).bind fun reply =>
    match reply with | .inl point => some point | .inr _ => none)).bind fun first =>
    match first with
    | .error invalid => .pure (.error invalid)
    | .ok before => match before.value with
      | .error invalid => .pure (.ok ⟨.error invalid, before.trace⟩)
      | .ok leftReading =>
          (readPointWith handler right point (.inr point) rfl (fun response => (project response).bind fun reply =>
            match reply with | .inl _ => none | .inr point => some point)).map fun second =>
              second.map fun after => ⟨after.value.map fun rightReading =>
                ⟨⟨leftReading.val, rightReading.val⟩, leftReading.property, rightReading.property⟩,
                before.trace ++ after.trace⟩

/-- Pointwise continuation agreement preserves the complete composed execution. -/
private theorem bind_execution_eq_all {Q R A B : Type}
    (first second : Protocol Q R A) (next other : A → Protocol Q R B)
    (oracle : Q → R) (before : first.run oracle = second.run oracle)
    (after : ∀ returned, (next returned).run oracle = (other returned).run oracle) :
    (first.bind next).run oracle = (second.bind other).run oracle :=
  Protocol.bind_execution_eq first second next other oracle before (after _)

/-- A response rejected by the projection is the final exchange of a pair.

The completed pair reports the owner failure at that exact exchange. A
successful left reading cannot contain a projection rejection before a right
reading is attempted. -/
theorem readPairUsing_rejected {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourcePoint leftSource) (right : SourcePoint rightSource) (point : Fraction.Rational)
    (oracle : OuterQuestion → OuterReply)
    (execution : Basic.Execution Query R (Except Failure (ReadingPair left right point)))
    (returned : ((readPairUsing handler project left right point).run oracle).value = .ok execution)
    (exchange : Basic.Exchange Query R) (member : exchange ∈ execution.trace)
    (rejected : project exchange.reply = none) :
    (∃ preceding, execution.trace = preceding ++ [exchange] ∧
      ∀ earlier, earlier ∈ preceding → project earlier.reply ≠ none) ∧
      execution.value = .error (.owner exchange.query) := by
  let leftDecode : R → Option (SourcePoint leftSource) := fun response =>
    (project response).bind fun reply => match reply with | .inl point => some point | .inr _ => none
  let rightDecode : R → Option (SourcePoint rightSource) := fun response =>
    (project response).bind fun reply => match reply with | .inl _ => none | .inr point => some point
  have leftRejected : leftDecode exchange.reply = none := by
    change (project exchange.reply).bind _ = none
    rw [rejected]
    rfl
  have rightRejected : rightDecode exchange.reply = none := by
    change (project exchange.reply).bind _ = none
    rw [rejected]
    rfl
  change (((readPointWith handler left point (.inl point) rfl leftDecode).bind fun first =>
    match first with
    | .error invalid => .pure (.error invalid)
    | .ok before => match before.value with
      | .error invalid => .pure (.ok ⟨.error invalid, before.trace⟩)
      | .ok leftReading =>
          (readPointWith handler right point (.inr point) rfl rightDecode).map fun second =>
            second.map fun after => ⟨after.value.map fun rightReading =>
              ⟨⟨leftReading.val, rightReading.val⟩, leftReading.property, rightReading.property⟩,
              before.trace ++ after.trace⟩).run oracle).value = .ok execution at returned
  rw [Protocol.bind_run_value] at returned
  cases leftRun : ((readPointWith handler left point (.inl point) rfl leftDecode).run oracle).value with
  | error failure =>
      rw [leftRun] at returned
      cases returned
  | ok before =>
      rw [leftRun] at returned
      dsimp only at returned
      cases leftValue : before.value with
      | error failure =>
          rw [leftValue] at returned
          cases returned
          obtain ⟨trace, value⟩ := readPointWith_rejected handler left point (.inl point) rfl
            leftDecode oracle before leftRun exchange member leftRejected
          constructor
          · refine ⟨[], trace, ?_⟩
            intro earlier earlierMember
            cases earlierMember
          · rw [leftValue] at value
            have sameFailure : failure = .owner exchange.query := Except.error.inj value
            rw [sameFailure]
      | ok leftReading =>
          rw [leftValue, Protocol.map_run_value] at returned
          cases rightRun : ((readPointWith handler right point (.inr point) rfl rightDecode).run oracle).value with
          | error failure =>
              rw [rightRun] at returned
              cases returned
          | ok after =>
              rw [rightRun] at returned
              cases returned
              cases (Purelib.Data.List.Membership.mem_append.mp member) with
              | inl firstMember =>
                  have bad := readPointWith_rejected handler left point (.inl point) rfl
                    leftDecode oracle before leftRun exchange firstMember leftRejected
                  have impossible := bad.2
                  rw [leftValue] at impossible
                  cases impossible
              | inr secondMember =>
                  obtain ⟨trace, value⟩ := readPointWith_rejected handler right point (.inr point) rfl
                    rightDecode oracle after rightRun exchange secondMember rightRejected
                  constructor
                  · refine ⟨before.trace, congrArg (before.trace ++ ·) trace, ?_⟩
                    intro earlier earlierMember missing
                    have decodeMissing : leftDecode earlier.reply = none := by
                      change (project earlier.reply).bind _ = none
                      rw [missing]
                      rfl
                    have bad := readPointWith_rejected handler left point (.inl point) rfl
                      leftDecode oracle before leftRun earlier earlierMember decodeMissing
                    have impossible := bad.2
                    rw [leftValue] at impossible
                    cases impossible
                  · change after.value.map _ = _
                    rw [value]
                    rfl

/-- Read both original parents through a checked handler with a total reply projection. -/
@[expose] def readPairWith {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Reply leftSource rightSource)
    (left : SourcePoint leftSource) (right : SourcePoint rightSource) (point : Fraction.Rational) :
    Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Query R (Except Failure (ReadingPair left right point)))) :=
  readPairUsing handler (fun response => some (project response)) left right point

/-- Partial-projection replies with the original owners and tags recover both parent readings. -/
theorem readPairUsing_answer {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourcePoint leftSource) (right : SourcePoint rightSource) (point : Fraction.Rational)
    (oracle : OuterQuestion → OuterReply) (leftReply rightReply : R)
    (leftPoint : SourcePoint leftSource) (rightPoint : SourcePoint rightSource)
    (leftReturned : ((handler (.inl point)).run oracle).value = .ok leftReply)
    (leftProjected : project leftReply = some (.inl leftPoint)) (leftTag : leftPoint.point = point)
    (rightReturned : ((handler (.inr point)).run oracle).value = .ok rightReply)
    (rightProjected : project rightReply = some (.inr rightPoint)) (rightTag : rightPoint.point = point) :
    ((readPairUsing handler project left right point).run oracle).value.map
      (fun execution => execution.value) = .ok (.ok (independentPair left right point)) := by
  let leftDecode : R → Option (SourcePoint leftSource) := fun response =>
    (project response).bind fun reply => match reply with | .inl point => some point | .inr _ => none
  let rightDecode : R → Option (SourcePoint rightSource) := fun response =>
    (project response).bind fun reply => match reply with | .inl _ => none | .inr point => some point
  have leftDecoded : leftDecode leftReply = some leftPoint := by
    dsimp only [leftDecode]
    rw [leftProjected]
    rfl
  have rightDecoded : rightDecode rightReply = some rightPoint := by
    dsimp only [rightDecode]
    rw [rightProjected]
    rfl
  have leftGood := readPointWith_answer handler left point (.inl point) rfl leftDecode oracle
    leftReply leftPoint leftReturned leftDecoded leftTag
  have rightGood := readPointWith_answer handler right point (.inr point) rfl rightDecode oracle
    rightReply rightPoint rightReturned rightDecoded rightTag
  unfold readPairUsing
  rw [Protocol.bind_run_value]
  change ((match ((readPointWith handler left point (.inl point) rfl leftDecode).run oracle).value with
    | .error invalid => Protocol.pure (.error invalid)
    | .ok before => match before.value with
      | .error invalid => Protocol.pure (.ok ⟨.error invalid, before.trace⟩)
      | .ok leftReading =>
          (readPointWith handler right point (.inr point) rfl rightDecode).map fun second =>
            second.map fun after => ⟨after.value.map fun rightReading =>
              ⟨⟨leftReading.val, rightReading.val⟩, leftReading.property, rightReading.property⟩,
              before.trace ++ after.trace⟩ : Protocol OuterQuestion OuterReply
                (Except Error (Basic.Execution Query R (Except Failure (ReadingPair left right point))))).run
                  oracle).value.map
      (fun execution => execution.value) = _
  cases leftRun : ((readPointWith handler left point (.inl point) rfl leftDecode).run oracle).value with
  | error invalid =>
      rw [leftRun] at leftGood
      cases leftGood
  | ok before =>
      rw [leftRun] at leftGood
      have beforeGood : before.value = .ok ⟨left.readAt point, rfl⟩ := Except.ok.inj leftGood
      dsimp only
      rw [beforeGood, Protocol.map_run_value]
      cases rightRun : ((readPointWith handler right point (.inr point) rfl rightDecode).run oracle).value with
      | error invalid =>
          rw [rightRun] at rightGood
          cases rightGood
      | ok after =>
          rw [rightRun] at rightGood
          have afterGood : after.value = .ok ⟨right.readAt point, rfl⟩ := Except.ok.inj rightGood
          simp only [Except.map, -eq_self, -iff_self]
          rw [afterGood]
          rfl

/-- Same-owner, same-tag replies recover the two original parent readings.

The handler may return retained cached points. This conditional value claim
does not identify or discard either execution's ordered trace. -/
theorem readPairWith_answer {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Reply leftSource rightSource)
    (left : SourcePoint leftSource) (right : SourcePoint rightSource) (point : Fraction.Rational)
    (oracle : OuterQuestion → OuterReply) (leftReply rightReply : R)
    (leftPoint : SourcePoint leftSource) (rightPoint : SourcePoint rightSource)
    (leftReturned : ((handler (.inl point)).run oracle).value = .ok leftReply)
    (leftProjected : project leftReply = .inl leftPoint) (leftTag : leftPoint.point = point)
    (rightReturned : ((handler (.inr point)).run oracle).value = .ok rightReply)
    (rightProjected : project rightReply = .inr rightPoint) (rightTag : rightPoint.point = point) :
    ((readPairWith handler project left right point).run oracle).value.map
      (fun execution => execution.value) = .ok (.ok (independentPair left right point)) := by
  let leftDecode : R → Option (SourcePoint leftSource) := fun response =>
    (some (project response)).bind fun reply => match reply with | .inl point => some point | .inr _ => none
  let rightDecode : R → Option (SourcePoint rightSource) := fun response =>
    (some (project response)).bind fun reply => match reply with | .inl _ => none | .inr point => some point
  have leftDecoded : leftDecode leftReply = some leftPoint := by
    dsimp only [leftDecode]
    rw [leftProjected]
    rfl
  have rightDecoded : rightDecode rightReply = some rightPoint := by
    dsimp only [rightDecode]
    rw [rightProjected]
    rfl
  have leftGood := readPointWith_answer handler left point (.inl point) rfl leftDecode oracle
    leftReply leftPoint leftReturned leftDecoded leftTag
  have rightGood := readPointWith_answer handler right point (.inr point) rfl rightDecode oracle
    rightReply rightPoint rightReturned rightDecoded rightTag
  unfold readPairWith readPairUsing
  dsimp only
  rw [Protocol.bind_run_value]
  change ((match ((readPointWith handler left point (.inl point) rfl leftDecode).run oracle).value with
    | .error invalid => Protocol.pure (.error invalid)
    | .ok before => match before.value with
      | .error invalid => Protocol.pure (.ok ⟨.error invalid, before.trace⟩)
      | .ok leftReading =>
          (readPointWith handler right point (.inr point) rfl rightDecode).map fun second =>
            second.map fun after => ⟨after.value.map fun rightReading =>
              ⟨⟨leftReading.val, rightReading.val⟩, leftReading.property, rightReading.property⟩,
              before.trace ++ after.trace⟩ : Protocol OuterQuestion OuterReply
                (Except Error (Basic.Execution Query R (Except Failure (ReadingPair left right point))))).run
                  oracle).value.map
      (fun execution => execution.value) = _
  cases leftRun : ((readPointWith handler left point (.inl point) rfl leftDecode).run oracle).value with
  | error invalid =>
      rw [leftRun] at leftGood
      cases leftGood
  | ok before =>
      rw [leftRun] at leftGood
      have beforeGood : before.value = .ok ⟨left.readAt point, rfl⟩ := Except.ok.inj leftGood
      dsimp only
      rw [beforeGood, Protocol.map_run_value]
      cases rightRun : ((readPointWith handler right point (.inr point) rfl rightDecode).run oracle).value with
      | error invalid =>
          rw [rightRun] at rightGood
          cases rightGood
      | ok after =>
          rw [rightRun] at rightGood
          have afterGood : after.value = .ok ⟨right.readAt point, rfl⟩ := Except.ok.inj rightGood
          simp only [Except.map, -eq_self, -iff_self]
          rw [afterGood]
          rfl

/-- A child occurrence in the original computed common refinement. -/
abbrev Entry {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) :=
  {entry // entry ∈ refinement.entries}

/-- Each common child has the original partition's unit-interval validity. -/
theorem entryValid {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {left : SourceFrontier leftSource} {right : SourceFrontier rightSource}
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement) :
    entry.val.child.Valid := by
  have member : entry.val.child ∈ refinement.partition.intervals := by
    rw [← refinement.children_eq]
    exact (Purelib.Data.List.Map.mem_map).mpr ⟨entry.val, entry.property, rfl⟩
  exact refinement.partition.valid entry.val.child member

/-- The original common child reads the left endpoint of its exact indexed occurrence. -/
@[expose] def originalChild {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement) :
    CommonReading left right :=
  readCommon left right entry.val (entryValid refinement entry) entry.val.child.start
    ⟨le_rfl, (entryValid refinement entry).2.1.le⟩

/-- Assemble an actual common child from the returned pair of original-parent readings. -/
@[expose] def returnedChild {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement)
    (pair : ReadingPair (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
      (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start) : CommonReading left right :=
  readCommonFromPair left right entry.val (entryValid refinement entry) entry.val.child.start
    ⟨le_rfl, (entryValid refinement entry).2.1.le⟩ pair

/-- The returned child is exactly the original common child, including both indexed owners. -/
theorem returnedChild_eq {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement)
    (pair : ReadingPair (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
      (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start) :
    returnedChild left right refinement entry pair = originalChild left right refinement entry := by
  unfold returnedChild originalChild readCommon readCommonWith
  rw [readingPair_eq pair]

/-- Ordered returned children certified against the exact original common occurrences. -/
abbrev Batch {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entries : List (Entry left right refinement)) :=
  {readings : List (CommonReading left right) // readings = entries.map (originalChild left right refinement)}

/-- Prepend the returned pair to the already returned common children. -/
@[expose] def prepend {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement)
    (remaining : List (Entry left right refinement))
    (pair : ReadingPair (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
      (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start)
    (tail : Batch left right refinement remaining) : Batch left right refinement (entry :: remaining) :=
  ⟨returnedChild left right refinement entry pair :: tail.val,
    congrArg₂ List.cons (returnedChild_eq left right refinement entry pair) tail.property⟩

/-- Observe the original indexed children with a finite handler and partial reply projection.

Each child consumes its actual parent readings once. The returned execution
records successful inner requests in order; either failure stops later work. -/
@[expose] def batchUsing {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    (entries : List (Entry left right refinement)) → Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Query R
        (Except Failure (Batch left right refinement entries))))
  | [] => .pure (.ok ⟨.ok ⟨[], rfl⟩, []⟩)
  | entry :: remaining =>
      (readPairUsing handler project (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
        (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start).bind fun first =>
        match first with
        | .error invalid => .pure (.error invalid)
        | .ok before => match before.value with
          | .error invalid => .pure (.ok ⟨.error invalid, before.trace⟩)
          | .ok pair => (batchUsing handler project left right refinement remaining).map fun second =>
              second.map fun after => ⟨after.value.map (prepend left right refinement entry remaining pair),
                before.trace ++ after.trace⟩

/-- A response rejected by the projection is the final exchange of the batch.

The batch keeps all preceding exchanges in order and reports the owner
failure at the rejected exchange. -/
theorem batchUsing_rejected {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entries : List (Entry left right refinement)) (oracle : OuterQuestion → OuterReply)
    (execution : Basic.Execution Query R (Except Failure (Batch left right refinement entries)))
    (returned : ((batchUsing handler project left right refinement entries).run oracle).value = .ok execution)
    (exchange : Basic.Exchange Query R) (member : exchange ∈ execution.trace)
    (rejected : project exchange.reply = none) :
    (∃ preceding, execution.trace = preceding ++ [exchange] ∧
      ∀ earlier, earlier ∈ preceding → project earlier.reply ≠ none) ∧
      execution.value = .error (.owner exchange.query) := by
  induction entries with
  | nil =>
      simp only [batchUsing, Protocol.pure, -eq_self, -iff_self] at returned
      cases returned
      cases member
  | cons entry remaining inductionHypothesis =>
      change (((readPairUsing handler project (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
        (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start).bind fun first =>
        match first with
        | .error invalid => .pure (.error invalid)
        | .ok before => match before.value with
          | .error invalid => .pure (.ok ⟨.error invalid, before.trace⟩)
          | .ok pair => (batchUsing handler project left right refinement remaining).map fun second =>
              second.map fun after => ⟨after.value.map (prepend left right refinement entry remaining pair),
                before.trace ++ after.trace⟩).run oracle).value = .ok execution at returned
      rw [Protocol.bind_run_value] at returned
      cases firstRun : ((readPairUsing handler project (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
        (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start).run oracle).value with
      | error failure =>
          rw [firstRun] at returned
          cases returned
      | ok before =>
          rw [firstRun] at returned
          dsimp only at returned
          cases firstValue : before.value with
          | error failure =>
              rw [firstValue] at returned
              cases returned
              obtain ⟨⟨preceding, trace, clean⟩, value⟩ := readPairUsing_rejected handler project
                (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
                (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start
                oracle before firstRun exchange member rejected
              constructor
              · exact ⟨preceding, trace, clean⟩
              · rw [firstValue] at value
                have sameFailure : failure = .owner exchange.query := Except.error.inj value
                rw [sameFailure]
          | ok pair =>
              rw [firstValue, Protocol.map_run_value] at returned
              cases tailRun : ((batchUsing handler project left right refinement remaining).run oracle).value with
              | error failure =>
                  rw [tailRun] at returned
                  cases returned
              | ok after =>
                  rw [tailRun] at returned
                  cases returned
                  cases (Purelib.Data.List.Membership.mem_append.mp member) with
                  | inl firstMember =>
                      have bad := readPairUsing_rejected handler project
                        (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
                        (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start
                        oracle before firstRun exchange firstMember rejected
                      have impossible := bad.2
                      rw [firstValue] at impossible
                      cases impossible
                  | inr tailMember =>
                      obtain ⟨⟨preceding, trace, clean⟩, value⟩ := inductionHypothesis after tailRun tailMember
                      constructor
                      · refine ⟨before.trace ++ preceding, ?_, ?_⟩
                        · change before.trace ++ after.trace = (before.trace ++ preceding) ++ [exchange]
                          rw [trace, Append.append_assoc]
                        · intro earlier earlierMember
                          cases (Purelib.Data.List.Membership.mem_append.mp earlierMember) with
                          | inl firstMember =>
                              intro missing
                              have bad := readPairUsing_rejected handler project
                                (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
                                (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start
                                oracle before firstRun earlier firstMember missing
                              have impossible := bad.2
                              rw [firstValue] at impossible
                              cases impossible
                          | inr tailMember => exact clean earlier tailMember
                      · change after.value.map _ = _
                        rw [value]
                        rfl

/-- Observe the original indexed children with a total reply projection. -/
@[expose] def batchWith {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Reply leftSource rightSource)
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entries : List (Entry left right refinement)) : Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Query R (Except Failure (Batch left right refinement entries)))) :=
  batchUsing handler (fun response => some (project response)) left right refinement entries

/-- Partial-projection replies recover every original common child. -/
theorem batchUsing_answer {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (oracle : OuterQuestion → OuterReply)
    (leftReply rightReply : Fraction.Rational → R)
    (leftPoint : Fraction.Rational → SourcePoint leftSource)
    (rightPoint : Fraction.Rational → SourcePoint rightSource)
    (leftReturned : ∀ point, ((handler (.inl point)).run oracle).value = .ok (leftReply point))
    (leftProjected : ∀ point, project (leftReply point) = some (.inl (leftPoint point)))
    (leftTag : ∀ point, (leftPoint point).point = point)
    (rightReturned : ∀ point, ((handler (.inr point)).run oracle).value = .ok (rightReply point))
    (rightProjected : ∀ point, project (rightReply point) = some (.inr (rightPoint point)))
    (rightTag : ∀ point, (rightPoint point).point = point) :
    ∀ entries : List (Entry left right refinement),
      ((batchUsing handler project left right refinement entries).run oracle).value.map
        (fun execution => execution.value) = .ok (.ok ⟨entries.map (originalChild left right refinement), rfl⟩)
  | [] => rfl
  | entry :: remaining => by
      let firstLeft := (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
      let firstRight := (right.partitioned.cellAtOwner entry.val.rightOwner).val.item
      let point := entry.val.child.start
      have firstGood := readPairUsing_answer handler project firstLeft firstRight point oracle
        (leftReply point) (rightReply point) (leftPoint point) (rightPoint point)
        (leftReturned point) (leftProjected point) (leftTag point)
        (rightReturned point) (rightProjected point) (rightTag point)
      have tailGood := batchUsing_answer handler project left right refinement oracle leftReply rightReply
        leftPoint rightPoint leftReturned leftProjected leftTag rightReturned rightProjected rightTag remaining
      change ((readPairUsing handler project firstLeft firstRight point).run
        oracle).value.map (fun execution => execution.value) = _ at firstGood
      change ((batchUsing handler project left right refinement remaining).run
        oracle).value.map (fun execution => execution.value) = _ at tailGood
      simp only [batchUsing, -eq_self, -iff_self]
      rw [Protocol.bind_run_value]
      cases firstRun : ((readPairUsing handler project
        firstLeft firstRight point).run oracle).value with
      | error invalid =>
          rw [firstRun] at firstGood
          cases firstGood
      | ok before =>
          rw [firstRun] at firstGood
          have beforeGood : before.value = .ok (independentPair firstLeft firstRight point) :=
            Except.ok.inj firstGood
          dsimp only
          rw [beforeGood, Protocol.map_run_value]
          cases tailRun : ((batchUsing handler project left right
            refinement remaining).run oracle).value with
          | error invalid =>
              rw [tailRun] at tailGood
              cases tailGood
          | ok after =>
              rw [tailRun] at tailGood
              have afterGood : after.value = .ok ⟨remaining.map (originalChild left right refinement), rfl⟩ :=
                Except.ok.inj tailGood
              simp only [Except.map, -eq_self, -iff_self]
              rw [afterGood]
              apply congrArg Except.ok
              apply congrArg Except.ok
              apply Subtype.ext
              change returnedChild left right refinement entry _ :: _ = _
              rw [returnedChild_eq]
              rfl

/-- Same-owner, same-tag replies recover every original common child in order.

The handler's actual returned payloads and cached points may differ from the
canonical source points. This value claim does not identify execution traces. -/
theorem batchWith_answer {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Reply leftSource rightSource)
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (oracle : OuterQuestion → OuterReply)
    (leftReply rightReply : Fraction.Rational → R)
    (leftPoint : Fraction.Rational → SourcePoint leftSource)
    (rightPoint : Fraction.Rational → SourcePoint rightSource)
    (leftReturned : ∀ point, ((handler (.inl point)).run oracle).value = .ok (leftReply point))
    (leftProjected : ∀ point, project (leftReply point) = .inl (leftPoint point))
    (leftTag : ∀ point, (leftPoint point).point = point)
    (rightReturned : ∀ point, ((handler (.inr point)).run oracle).value = .ok (rightReply point))
    (rightProjected : ∀ point, project (rightReply point) = .inr (rightPoint point))
    (rightTag : ∀ point, (rightPoint point).point = point) :
    ∀ entries : List (Entry left right refinement),
      ((batchWith handler project left right refinement entries).run oracle).value.map
        (fun execution => execution.value) = .ok (.ok ⟨entries.map (originalChild left right refinement), rfl⟩)
  | [] => rfl
  | entry :: remaining => by
      let firstLeft := (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
      let firstRight := (right.partitioned.cellAtOwner entry.val.rightOwner).val.item
      let point := entry.val.child.start
      have firstGood := readPairWith_answer handler project firstLeft firstRight point oracle
        (leftReply point) (rightReply point) (leftPoint point) (rightPoint point)
        (leftReturned point) (leftProjected point) (leftTag point)
        (rightReturned point) (rightProjected point) (rightTag point)
      have tailGood := batchWith_answer handler project left right refinement oracle leftReply rightReply
        leftPoint rightPoint leftReturned leftProjected leftTag rightReturned rightProjected rightTag remaining
      change ((readPairUsing handler (fun response => some (project response)) firstLeft firstRight point).run
        oracle).value.map (fun execution => execution.value) = _ at firstGood
      change ((batchUsing handler (fun response => some (project response)) left right refinement remaining).run
        oracle).value.map (fun execution => execution.value) = _ at tailGood
      simp only [batchWith, batchUsing, -eq_self, -iff_self]
      rw [Protocol.bind_run_value]
      cases firstRun : ((readPairUsing handler (fun response => some (project response))
        firstLeft firstRight point).run oracle).value with
      | error invalid =>
          rw [firstRun] at firstGood
          cases firstGood
      | ok before =>
          rw [firstRun] at firstGood
          have beforeGood : before.value = .ok (independentPair firstLeft firstRight point) :=
            Except.ok.inj firstGood
          dsimp only
          rw [beforeGood, Protocol.map_run_value]
          cases tailRun : ((batchUsing handler (fun response => some (project response)) left right
            refinement remaining).run oracle).value with
          | error invalid =>
              rw [tailRun] at tailGood
              cases tailGood
          | ok after =>
              rw [tailRun] at tailGood
              have afterGood : after.value = .ok ⟨remaining.map (originalChild left right refinement), rfl⟩ :=
                Except.ok.inj tailGood
              simp only [Except.map, -eq_self, -iff_self]
              rw [afterGood]
              apply congrArg Except.ok
              apply congrArg Except.ok
              apply Subtype.ext
              change returnedChild left right refinement entry _ :: _ = _
              rw [returnedChild_eq]
              rfl

/-- Assemble the actual returned common refinement without re-reading either source. -/
@[expose] def assemble {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (returned : Batch left right (Unit.Common.commonRefinement left.partition right.partition)
      (Unit.Common.commonRefinement left.partition right.partition).entries.attach) : CommonReadings left right := by
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  have entries_eq : returned.val.map CommonReading.entry = refinement.entries := by
    rw [returned.property, Purelib.Data.List.Map.map_map]
    change refinement.entries.attach.map Subtype.val = refinement.entries
    exact Purelib.Data.List.attach_map_subtype_val _
  exact ⟨refinement, returned.val, entries_eq⟩

/-- The assembled returned children are the complete original common comparison. -/
theorem assemble_eq {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (returned : Batch left right (Unit.Common.commonRefinement left.partition right.partition)
      (Unit.Common.commonRefinement left.partition right.partition).entries.attach) :
    assemble left right returned = commonReadings left right := by
  refine CommonReadings.ext _ _ ?_ ?_
  · rfl
  · exact returned.property

/-- A returned common refinement certified as the original ordered comparison. -/
abbrev Certified {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :=
  {common : CommonReadings left right // common = commonReadings left right}

/-- Construct the actual certified common comparison with a partial reply projection.

The result retains the original comparison's complete successful inner trace.
The handler's own finite protocol retains its separate outer execution trace. -/
@[expose] def certifiedUsing {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Query R (Except Failure (Certified left right)))) :=
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  (batchUsing handler project left right refinement refinement.entries.attach).map fun returned =>
    returned.map fun execution => ⟨execution.value.map fun children =>
      ⟨assemble left right children, assemble_eq left right children⟩, execution.trace⟩

/-- Equal handler runs preserve the actual point result, reply and outer trace. -/
private theorem readPointWith_execution_congr {source : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (first second : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (retained : SourcePoint source) (point : Fraction.Rational) (question : Query)
    (questionPoint : question.elim id id = point) (decode : R → Option (SourcePoint source))
    (oracle : OuterQuestion → OuterReply)
    (same : ∀ query, (first query).run oracle = (second query).run oracle) :
    (readPointWith first retained point question questionPoint decode).run oracle =
      (readPointWith second retained point question questionPoint decode).run oracle := by
  unfold readPointWith
  cases retained.savedReading point with
  | some reading => rfl
  | none => exact Protocol.map_execution_eq _ _ _ oracle (same question)

/-- Equal forwarded runs preserve both original point readings and complete traces. -/
private theorem readPairUsing_execution_congr {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (first second : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourcePoint leftSource) (right : SourcePoint rightSource) (point : Fraction.Rational)
    (oracle : OuterQuestion → OuterReply)
    (same : ∀ question, (first question).run oracle = (second question).run oracle) :
    (readPairUsing first project left right point).run oracle =
      (readPairUsing second project left right point).run oracle := by
  unfold readPairUsing
  apply bind_execution_eq_all _ _ _ _ oracle
  · exact readPointWith_execution_congr first second left point (.inl point) rfl _ oracle same
  · intro returned
    cases returned with
    | error invalid => rfl
    | ok before =>
        dsimp only
        cases before.value with
        | error invalid => rfl
        | ok leftReading =>
            exact Protocol.map_execution_eq _ _ _ oracle
              (readPointWith_execution_congr first second right point (.inr point) rfl _ oracle same)

/-- Equal handlers preserve every finite batch occurrence and the first stopping failure. -/
private theorem batchUsing_execution_congr {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (first second : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (oracle : OuterQuestion → OuterReply)
    (same : ∀ question, (first question).run oracle = (second question).run oracle) :
    ∀ entries : List (Entry left right refinement),
      (batchUsing first project left right refinement entries).run oracle =
        (batchUsing second project left right refinement entries).run oracle
  | [] => rfl
  | entry :: remaining => by
      simp only [batchUsing]
      apply bind_execution_eq_all _ _ _ _ oracle
      · exact readPairUsing_execution_congr first second project
          (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
          (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start oracle same
      · intro returned
        cases returned with
        | error invalid => rfl
        | ok before =>
            dsimp only
            cases before.value with
            | error invalid => rfl
            | ok pair =>
                exact Protocol.map_execution_eq _ _ _ oracle
                  (batchUsing_execution_congr first second project left right refinement oracle same remaining)

/-- Equal handler executions preserve the certified comparison and both actual traces.

The inner result retains every original reply, including a rejected payload.
The outer result retains the same ordered forwarding exchanges and any
transport failure; no equality of handler functions is required. -/
theorem certifiedUsing_execution_congr {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (first second : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply)
    (same : ∀ question, (first question).run oracle = (second question).run oracle) :
    (certifiedUsing first project left right).run oracle =
      (certifiedUsing second project left right).run oracle := by
  unfold certifiedUsing
  exact Protocol.map_execution_eq _ _ _ oracle
    (batchUsing_execution_congr first second project left right
      (Unit.Common.commonRefinement left.partition right.partition) oracle same _)

/-- A response rejected by the projection is the final certification exchange.

Certification preserves the complete batch trace and its failure at the
original rejected question. -/
theorem certifiedUsing_rejected {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply)
    (execution : Basic.Execution Query R (Except Failure (Certified left right)))
    (returned : ((certifiedUsing handler project left right).run oracle).value = .ok execution)
    (exchange : Basic.Exchange Query R) (member : exchange ∈ execution.trace)
    (rejected : project exchange.reply = none) :
    (∃ preceding, execution.trace = preceding ++ [exchange] ∧
      ∀ earlier, earlier ∈ preceding → project earlier.reply ≠ none) ∧
      execution.value = .error (.owner exchange.query) := by
  unfold certifiedUsing at returned
  rw [Protocol.map_run_value] at returned
  cases batchRun : ((batchUsing handler project left right
    (Unit.Common.commonRefinement left.partition right.partition)
    (Unit.Common.commonRefinement left.partition right.partition).entries.attach).run oracle).value with
  | error failure =>
      rw [batchRun] at returned
      cases returned
  | ok before =>
      rw [batchRun] at returned
      cases returned
      obtain ⟨trace, value⟩ := batchUsing_rejected handler project left right
        (Unit.Common.commonRefinement left.partition right.partition)
        (Unit.Common.commonRefinement left.partition right.partition).entries.attach
        oracle before batchRun exchange member rejected
      constructor
      · exact trace
      · change before.value.map _ = _
        rw [value]
        rfl

/-- Construct the certified common comparison with a total reply projection. -/
@[expose] def certifiedWith {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Reply leftSource rightSource)
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    Protocol OuterQuestion OuterReply
      (Except Error (Basic.Execution Query R (Except Failure (Certified left right)))) :=
  certifiedUsing handler (fun response => some (project response)) left right

/-- Pointwise equal handler results give the same complete retained point execution.

The handlers may issue different outer requests. Their returned payloads,
including errors, determine the original point request and its inner trace. -/
theorem readPointWith_value_congr {source : Fraction.Rational → Fraction.Rational}
    {R Error Question₁ Reply₁ Question₂ Reply₂ : Type}
    (first : Query → Protocol Question₁ Reply₁ (Except Error R))
    (second : Query → Protocol Question₂ Reply₂ (Except Error R))
    (oracle₁ : Question₁ → Reply₁) (oracle₂ : Question₂ → Reply₂)
    (agree : ∀ question, ((first question).run oracle₁).value = ((second question).run oracle₂).value)
    (retained : SourcePoint source) (point : Fraction.Rational) (question : Query)
    (questionPoint : question.elim id id = point) (decode : R → Option (SourcePoint source)) :
    ((readPointWith first retained point question questionPoint decode).run oracle₁).value =
      ((readPointWith second retained point question questionPoint decode).run oracle₂).value := by
  unfold readPointWith
  cases retained.savedReading point with
  | none => rw [Protocol.map_run_value, Protocol.map_run_value, agree]
  | some reading => rfl

/-- Pointwise equal handler results preserve the complete ordered pair execution. -/
theorem readPairWith_value_congr {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R Error Question₁ Reply₁ Question₂ Reply₂ : Type}
    (first : Query → Protocol Question₁ Reply₁ (Except Error R))
    (second : Query → Protocol Question₂ Reply₂ (Except Error R))
    (oracle₁ : Question₁ → Reply₁) (oracle₂ : Question₂ → Reply₂)
    (agree : ∀ question, ((first question).run oracle₁).value = ((second question).run oracle₂).value)
    (project : R → Reply leftSource rightSource)
    (left : SourcePoint leftSource) (right : SourcePoint rightSource) (point : Fraction.Rational) :
    ((readPairWith first project left right point).run oracle₁).value =
      ((readPairWith second project left right point).run oracle₂).value := by
  unfold readPairWith readPairUsing
  rw [Protocol.bind_run_value, Protocol.bind_run_value]
  let decodeLeft : R → Option (SourcePoint leftSource) := fun response =>
    (some (project response)).bind fun reply =>
      match reply with | .inl reading => some reading | .inr _ => none
  let decodeRight : R → Option (SourcePoint rightSource) := fun response =>
    (some (project response)).bind fun reply =>
      match reply with | .inl _ => none | .inr reading => some reading
  rw [readPointWith_value_congr first second oracle₁ oracle₂ agree left point (.inl point) rfl decodeLeft]
  generalize ((readPointWith second left point (.inl point) rfl decodeLeft).run oracle₂).value = returned
  cases returned with
  | error invalid => rfl
  | ok before =>
      obtain ⟨value, trace⟩ := before
      cases value with
      | error invalid => rfl
      | ok leftReading =>
          rw [Protocol.map_run_value, Protocol.map_run_value,
            readPointWith_value_congr first second oracle₁ oracle₂ agree right point (.inr point) rfl decodeRight]

/-- Pointwise equal handler results preserve every original batch occurrence and its inner trace. -/
theorem batchWith_value_congr {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R Error Question₁ Reply₁ Question₂ Reply₂ : Type}
    (first : Query → Protocol Question₁ Reply₁ (Except Error R))
    (second : Query → Protocol Question₂ Reply₂ (Except Error R))
    (oracle₁ : Question₁ → Reply₁) (oracle₂ : Question₂ → Reply₂)
    (agree : ∀ question, ((first question).run oracle₁).value = ((second question).run oracle₂).value)
    (project : R → Reply leftSource rightSource)
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    ∀ entries : List (Entry left right refinement),
      ((batchWith first project left right refinement entries).run oracle₁).value =
        ((batchWith second project left right refinement entries).run oracle₂).value
  | [] => rfl
  | entry :: remaining => by
      simp only [batchWith, batchUsing, -eq_self, -iff_self]
      have pairEqual := readPairWith_value_congr first second oracle₁ oracle₂ agree project
        (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
        (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start
      change ((readPairUsing first (fun response => some (project response))
        (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
        (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start).run oracle₁).value =
        ((readPairUsing second (fun response => some (project response))
          (left.partitioned.cellAtOwner entry.val.leftOwner).val.item
          (right.partitioned.cellAtOwner entry.val.rightOwner).val.item entry.val.child.start).run oracle₂).value
        at pairEqual
      have tailEqual := batchWith_value_congr first second oracle₁ oracle₂ agree project left right refinement remaining
      change ((batchUsing first (fun response => some (project response)) left right refinement remaining).run
        oracle₁).value = ((batchUsing second (fun response => some (project response)) left right refinement
          remaining).run oracle₂).value at tailEqual
      rw [Protocol.bind_run_value, Protocol.bind_run_value, pairEqual]
      split
      · rfl
      · split
        · rfl
        · rw [Protocol.map_run_value, Protocol.map_run_value, tailEqual]

/-- Equal handler results preserve the complete certified inner execution.

This includes its exact result, failure and ordered request/reply trace;
the two handlers' separate outer traces are not asserted equal. -/
theorem certifiedWith_value_congr {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R Error Question₁ Reply₁ Question₂ Reply₂ : Type}
    (first : Query → Protocol Question₁ Reply₁ (Except Error R))
    (second : Query → Protocol Question₂ Reply₂ (Except Error R))
    (oracle₁ : Question₁ → Reply₁) (oracle₂ : Question₂ → Reply₂)
    (agree : ∀ question, ((first question).run oracle₁).value = ((second question).run oracle₂).value)
    (project : R → Reply leftSource rightSource)
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    ((certifiedWith first project left right).run oracle₁).value =
      ((certifiedWith second project left right).run oracle₂).value := by
  have same := batchWith_value_congr first second oracle₁ oracle₂ agree project left right
    (Unit.Common.commonRefinement left.partition right.partition)
    (Unit.Common.commonRefinement left.partition right.partition).entries.attach
  change ((batchUsing first (fun response => some (project response)) left right
    (Unit.Common.commonRefinement left.partition right.partition)
    (Unit.Common.commonRefinement left.partition right.partition).entries.attach).run oracle₁).value =
    ((batchUsing second (fun response => some (project response)) left right
      (Unit.Common.commonRefinement left.partition right.partition)
      (Unit.Common.commonRefinement left.partition right.partition).entries.attach).run oracle₂).value at same
  unfold certifiedWith certifiedUsing
  rw [Protocol.map_run_value, Protocol.map_run_value, same]

/-- Partial-projection replies recover the certified common comparison. -/
theorem certifiedUsing_answer {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Option (Reply leftSource rightSource))
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply)
    (leftReply rightReply : Fraction.Rational → R)
    (leftPoint : Fraction.Rational → SourcePoint leftSource)
    (rightPoint : Fraction.Rational → SourcePoint rightSource)
    (leftReturned : ∀ point, ((handler (.inl point)).run oracle).value = .ok (leftReply point))
    (leftProjected : ∀ point, project (leftReply point) = some (.inl (leftPoint point)))
    (leftTag : ∀ point, (leftPoint point).point = point)
    (rightReturned : ∀ point, ((handler (.inr point)).run oracle).value = .ok (rightReply point))
    (rightProjected : ∀ point, project (rightReply point) = some (.inr (rightPoint point)))
    (rightTag : ∀ point, (rightPoint point).point = point) :
    ((certifiedUsing handler project left right).run oracle).value.map
      (fun execution => execution.value) = .ok (.ok ⟨commonReadings left right, rfl⟩) := by
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  have batchGood := batchUsing_answer handler project left right refinement oracle leftReply rightReply
    leftPoint rightPoint leftReturned leftProjected leftTag rightReturned rightProjected rightTag
      refinement.entries.attach
  change ((batchUsing handler project left right refinement
    refinement.entries.attach).run oracle).value.map (fun execution => execution.value) = _ at batchGood
  unfold certifiedUsing
  rw [Protocol.map_run_value]
  cases batchRun : ((batchUsing handler project left right
    refinement refinement.entries.attach).run oracle).value with
  | error invalid =>
      rw [batchRun] at batchGood
      cases batchGood
  | ok execution =>
      rw [batchRun] at batchGood
      have executionGood : execution.value = .ok
          ⟨refinement.entries.attach.map (originalChild left right refinement), rfl⟩ := Except.ok.inj batchGood
      simp only [Except.map, -eq_self, -iff_self]
      rw [executionGood]
      apply congrArg Except.ok
      apply congrArg Except.ok
      apply Subtype.ext
      exact assemble_eq left right _

/-- Same-owner, same-tag replies recover the original complete certified comparison.

The result retains the comparison assembled from the actual returned points.
This value claim does not identify the inner or outer execution traces. -/
theorem certifiedWith_answer {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {R OuterQuestion OuterReply Error : Type}
    (handler : Query → Protocol OuterQuestion OuterReply (Except Error R))
    (project : R → Reply leftSource rightSource)
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : OuterQuestion → OuterReply)
    (leftReply rightReply : Fraction.Rational → R)
    (leftPoint : Fraction.Rational → SourcePoint leftSource)
    (rightPoint : Fraction.Rational → SourcePoint rightSource)
    (leftReturned : ∀ point, ((handler (.inl point)).run oracle).value = .ok (leftReply point))
    (leftProjected : ∀ point, project (leftReply point) = .inl (leftPoint point))
    (leftTag : ∀ point, (leftPoint point).point = point)
    (rightReturned : ∀ point, ((handler (.inr point)).run oracle).value = .ok (rightReply point))
    (rightProjected : ∀ point, project (rightReply point) = .inr (rightPoint point))
    (rightTag : ∀ point, (rightPoint point).point = point) :
    ((certifiedWith handler project left right).run oracle).value.map
      (fun execution => execution.value) = .ok (.ok ⟨commonReadings left right, rfl⟩) := by
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  have batchGood := batchWith_answer handler project left right refinement oracle leftReply rightReply
    leftPoint rightPoint leftReturned leftProjected leftTag rightReturned rightProjected rightTag
      refinement.entries.attach
  change ((batchUsing handler (fun response => some (project response)) left right refinement
    refinement.entries.attach).run oracle).value.map (fun execution => execution.value) = _ at batchGood
  unfold certifiedWith certifiedUsing
  rw [Protocol.map_run_value]
  cases batchRun : ((batchUsing handler (fun response => some (project response)) left right
    refinement refinement.entries.attach).run oracle).value with
  | error invalid =>
      rw [batchRun] at batchGood
      cases batchGood
  | ok execution =>
      rw [batchRun] at batchGood
      have executionGood : execution.value = .ok
          ⟨refinement.entries.attach.map (originalChild left right refinement), rfl⟩ := Except.ok.inj batchGood
      simp only [Except.map, -eq_self, -iff_self]
      rw [executionGood]
      apply congrArg Except.ok
      apply congrArg Except.ok
      apply Subtype.ext
      exact assemble_eq left right _

/-- Construct the original common refinement from the same returned source observations.

The finite handler displays each actual request with its original owner and
tag. Returned children assemble the certified comparison without requesting
either source again; owner and tag failures stop the same traversal. -/
@[expose] def certifiedComputation {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    Protocol Query (Reply leftSource rightSource) (Except Failure (Certified left right)) :=
  let handler : Query → Protocol Query (Reply leftSource rightSource)
      (Except Empty (Reply leftSource rightSource)) :=
    fun question => (Protocol.query question).map Except.ok
  (certifiedWith handler id left right).map fun returned =>
    match returned with
    | .error impossible => nomatch impossible
    | .ok execution => execution.value

/-- Original source replies return the complete certified common refinement. -/
theorem certified_original {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    ((certifiedComputation left right).run (originalReply leftSource rightSource)).value =
      .ok ⟨commonReadings left right, rfl⟩ := by
  let handler : Query → Protocol Query (Reply leftSource rightSource)
      (Except Empty (Reply leftSource rightSource)) :=
    fun question => (Protocol.query question).map Except.ok
  let oracle := originalReply leftSource rightSource
  have good := certifiedWith_answer handler id left right oracle
    (fun point => .inl (originalPoint leftSource point))
    (fun point => .inr (originalPoint rightSource point))
    (originalPoint leftSource) (originalPoint rightSource)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  unfold certifiedComputation
  rw [Protocol.map_run_value]
  cases returned : ((certifiedWith handler id left right).run oracle).value with
  | error impossible => exact nomatch impossible
  | ok execution =>
      rw [returned] at good
      exact Except.ok.inj good

/-- Exact replay retains the certified comparison without repeating either source request. -/
theorem certified_replay {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    (certifiedComputation left right).replayExact
      ((certifiedComputation left right).run (originalReply leftSource rightSource)).trace =
        .ok (.ok ⟨commonReadings left right, rfl⟩) := by
  rw [(certifiedComputation left right).replayExact_run, certified_original]

/-- Changes outside the certified comparison's actual trace preserve its complete execution. -/
theorem certified_payload_erasure {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    {Payload : Type} (payload : Payload) (outside : Payload → Query → Reply leftSource rightSource) :
    (certifiedComputation left right).run (Boundary.Trace.overlay
      ((certifiedComputation left right).run (originalReply leftSource rightSource)).trace (outside payload)) =
      (certifiedComputation left right).run (originalReply leftSource rightSource) :=
  (certifiedComputation left right).annotation_erasure (originalReply leftSource rightSource) payload outside

/-- Project the actual certified comparison to its original common readings.

The projection shares the same finite traversal and source observations;
it does not execute or assemble a second comparison. -/
@[expose] def computation {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    Protocol Query (Reply leftSource rightSource) (Except Failure (CommonReadings left right)) :=
  (certifiedComputation left right).map fun returned => returned.map Subtype.val

/-- The certified and plain views have the same result after projection and the same ordered trace.

The law covers every oracle, including replies rejected for a wrong owner or
tag. Both views consume the same original batch and assembly operations. -/
theorem certified_projection {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    (oracle : Query → Reply leftSource rightSource) :
    let certified := (certifiedComputation left right).run oracle
    let plain := (computation left right).run oracle
    certified.value.map Subtype.val = plain.value ∧ certified.trace = plain.trace := by
  unfold computation
  constructor
  · exact (Protocol.map_run_value (fun returned => returned.map Subtype.val)
      (certifiedComputation left right) oracle).symm
  · exact (Protocol.map_run_trace (fun returned => returned.map Subtype.val)
      (certifiedComputation left right) oracle).symm

/-- Original-source execution returns the complete original common comparison. -/
theorem computation_original {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    ((computation left right).run (originalReply leftSource rightSource)).value =
      .ok (commonReadings left right) := by
  unfold computation
  rw [Protocol.map_run_value, certified_original]
  rfl

/-- Exact replay recovers the original comparison without repeating either displayed source request. -/
theorem computation_replay {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource) :
    (computation left right).replayExact
      ((computation left right).run (originalReply leftSource rightSource)).trace =
        .ok (.ok (commonReadings left right)) := by
  rw [(computation left right).replayExact_run, computation_original]

/-- Replies outside the actual comparison trace preserve its complete result and ordered trace. -/
theorem payload_erasure {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    (left : SourceFrontier leftSource) (right : SourceFrontier rightSource)
    {Payload : Type} (payload : Payload) (outside : Payload → Query → Reply leftSource rightSource) :
    (computation left right).run (Boundary.Trace.overlay
      ((computation left right).run (originalReply leftSource rightSource)).trace (outside payload)) =
      (computation left right).run (originalReply leftSource rightSource) :=
  (computation left right).annotation_erasure (originalReply leftSource rightSource) payload outside

/-- The actually returned common readings pay for the two retained integral answers. -/
theorem returned_answers_difference_le {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {left : SourceFrontier leftSource} {right : SourceFrontier rightSource}
    (common : CommonReadings left right) (leftAnswer rightAnswer : Fraction.Rational)
    (leftInside : (integralBound left.cells).Contains leftAnswer)
    (rightInside : (integralBound right.cells).Contains rightAnswer) :
    Fraction.abs (leftAnswer - rightAnswer) ≤
      (integralBound left.cells).width + (integralBound right.cells).width + common.pointBudget :=
  common.answers_difference_le leftAnswer rightAnswer leftInside rightInside

end Purelib.Integration.SourceFrontier.Comparison.Observation

end
