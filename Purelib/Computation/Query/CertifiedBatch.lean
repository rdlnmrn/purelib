module

public import Purelib.Computation.Query.Computation
public import Purelib.Data.List.Map

/-! Ordered certified batches of dependent query results. -/

public section

universe u v w x y z a b c

namespace Purelib.Computation.Query.Program

variable {Index : Type u} {Item : Type v} {Error : Type w}

/-- An ordered list certified against its original target at every index. -/
abbrev CertifiedBatch (target : Index → Item) (indices : List Index) :=
  {items : List Item // items = indices.map target}

/-- Prepend an actual returned indexed value to a certified ordered tail. -/
@[expose] def CertifiedBatch.prepend (target : Index → Item) (Point : Index → Type x)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (index : Index) (point : Point index) (indices : List Index) (tail : CertifiedBatch target indices) :
    CertifiedBatch target (index :: indices) :=
  ⟨build index point :: tail.val, congrArg₂ List.cons (correct index point) tail.property⟩

set_option genInjectivity false in
/-- A stopped batch retains its actual certified prefix and its original remaining indices.

The failed occurrence is between the completed prefix and unattempted suffix;
the retained equality identifies that ordering with the original input list. -/
structure CertifiedBatch.Stopped (target : Index → Item) (indices : List Index) (Error : Type w) where
  /-- The exact ordered indices whose values were returned before failure. -/ before : List Index
  /-- The original occurrence whose request failed. -/ failed : Index
  /-- The original occurrences not yet attempted. -/ after : List Index
  /-- The original list decomposes into the retained prefix, failure and suffix. -/ indices_eq :
    indices = before ++ failed :: after
  /-- The actual completed values and their exact target certificate. -/ completed : CertifiedBatch target before
  /-- The original point operation's failure, including any accumulated work. -/ reason : Error

/-- Retain one actual returned item before an already stopped certified tail. -/
@[expose] def CertifiedBatch.Stopped.prepend (target : Index → Item) (Point : Index → Type x)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error) (index : Index) (point : Point index)
    (remaining : List Index) (stopped : CertifiedBatch.Stopped target remaining Error) :
    CertifiedBatch.Stopped target (index :: remaining) Error :=
  ⟨index :: stopped.before, stopped.failed, stopped.after,
    congrArg (List.cons index) stopped.indices_eq,
    CertifiedBatch.prepend target Point build correct index point stopped.before stopped.completed,
    retainFailure index point stopped.reason⟩

/-- Concatenate two actual certified batches without reconstructing either value list. -/
@[expose] def CertifiedBatch.append (target : Index → Item) (before after : List Index)
    (first : CertifiedBatch target before) (second : CertifiedBatch target after) :
    CertifiedBatch target (before ++ after) :=
  ⟨first.val ++ second.val,
    (congrArg₂ List.append first.property second.property).trans
      (Purelib.Data.List.Map.map_append target before after).symm⟩

/-- Finish a stopped batch using its actual saved prefix, returned failed point and certified suffix. -/
@[expose] def CertifiedBatch.Stopped.finish (target : Index → Item) (Point : Index → Type x)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    {indices : List Index} (stopped : CertifiedBatch.Stopped target indices Error) (point : Point stopped.failed)
    (after : CertifiedBatch target stopped.after) : CertifiedBatch target indices :=
  stopped.indices_eq.symm ▸
    CertifiedBatch.append target stopped.before (stopped.failed :: stopped.after) stopped.completed
      (CertifiedBatch.prepend target Point build correct stopped.failed point stopped.after after)

/-- Advance a stopped batch through its failed point and retain any later stopped suffix.

The new certified prefix contains the exact prior prefix, the returned point
and the actual completed suffix; the original failed occurrence and remaining
indices retain their order. The later error may carry an updated cache owner. -/
@[expose] def CertifiedBatch.Stopped.advance (target : Index → Item) (Point : Index → Type x)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    {indices : List Index} (stopped : CertifiedBatch.Stopped target indices Error) (point : Point stopped.failed)
    {NextError : Type y} (later : CertifiedBatch.Stopped target stopped.after NextError) :
    CertifiedBatch.Stopped target indices NextError := by
  have suffix := congrArg (fun tail : List Index => stopped.before ++ stopped.failed :: tail) later.indices_eq
  have grouped := (List.append_assoc stopped.before (stopped.failed :: later.before)
    (later.failed :: later.after)).symm
  exact ⟨stopped.before ++ stopped.failed :: later.before, later.failed, later.after,
    stopped.indices_eq.trans (suffix.trans grouped),
    CertifiedBatch.append target stopped.before (stopped.failed :: later.before) stopped.completed
      (CertifiedBatch.prepend target Point build correct stopped.failed point later.before later.completed),
    later.reason⟩

/-- Stop at the current occurrence with an empty completed prefix. -/
@[expose] def CertifiedBatch.Stopped.initial (target : Index → Item) (index : Index)
    (remaining : List Index) (reason : Error) : CertifiedBatch.Stopped target (index :: remaining) Error :=
  ⟨[], index, remaining, rfl, ⟨[], rfl⟩, reason⟩

/-- Retain a returned point before a completed or stopped tail. -/
@[expose] def CertifiedBatch.prependResult (target : Index → Item) (Point : Index → Type x)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error) (index : Index) (point : Point index)
    (remaining : List Index) (after : Except (CertifiedBatch.Stopped target remaining Error)
      (CertifiedBatch target remaining)) :
    Except (CertifiedBatch.Stopped target (index :: remaining) Error) (CertifiedBatch target (index :: remaining)) :=
  match after with
  | .error invalid => .error
      (CertifiedBatch.Stopped.prepend target Point build correct retainFailure index point remaining invalid)
  | .ok tail => .ok (CertifiedBatch.prepend target Point build correct index point remaining tail)

end Purelib.Computation.Query.Program

namespace Purelib.Computation.Query.Protocol

open Purelib.Computation.Query
open _root_.Purelib.Computation.Query renaming Protocol -> Protocol

variable {Index : Type u} {Item : Type v} {Question : Type w} {Reply : Type x} {Error : Type y}

/-- Execute an indexed batch and retain its exact certified prefix on failure.

The original occurrence list drives the finite recursion. Each point action
runs once, and failure retains its original index and untouched suffix. -/
@[expose] def certifiedBatchProgress (target : Index → Item) (Point : Index → Type z)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → Protocol Question Reply (Except Error (Point index))) :
    (indices : List Index) → Protocol Question Reply
      (Except (Program.CertifiedBatch.Stopped target indices Error) (Program.CertifiedBatch target indices))
  | [] => .pure (.ok ⟨[], rfl⟩)
  | index :: remaining => (point index).bind fun returned =>
      match returned with
      | .error invalid => .pure (.error (Program.CertifiedBatch.Stopped.initial target index remaining invalid))
      | .ok value => (certifiedBatchProgress target Point build correct retainFailure point remaining).map
          (Program.CertifiedBatch.prependResult target Point build correct retainFailure index value remaining)

/-- Execute an indexed batch and return its retained failure or its actual certified items. -/
@[expose] def certifiedBatch (target : Index → Item) (Point : Index → Type z)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → Protocol Question Reply (Except Error (Point index))) (indices : List Index) :
    Protocol Question Reply (Except Error (Program.CertifiedBatch target indices)) :=
  (certifiedBatchProgress target Point build correct retainFailure point indices).map fun result =>
    match result with
    | .error stopped => .error stopped.reason
    | .ok completed => .ok completed

/-- Original point replies return the exact target items at all retained indices. -/
theorem certifiedBatchProgress_original (target : Index → Item) (Point : Index → Type z)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → Protocol Question Reply (Except Error (Point index)))
    (oracle : Question → Reply) (expected : (index : Index) → Point index)
    (point_original : ∀ index, ((point index).run oracle).value = .ok (expected index)) :
    ∀ indices : List Index,
      ((certifiedBatchProgress target Point build correct retainFailure point indices).run oracle).value =
        .ok ⟨indices.map target, rfl⟩
  | [] => rfl
  | index :: remaining => by
      change (((point index).bind fun returned =>
        (match returned with
        | .error invalid => Protocol.pure (Except.error ⟨[], index, remaining, rfl, ⟨[], rfl⟩, invalid⟩)
        | .ok value => (certifiedBatchProgress target Point build correct retainFailure point remaining).map
            fun (after : Except (Program.CertifiedBatch.Stopped target remaining Error)
              (Program.CertifiedBatch target remaining)) =>
              match after with
              | .error invalid => Except.error
                  (Program.CertifiedBatch.Stopped.prepend target Point build correct retainFailure index value
                    remaining invalid)
              | .ok tail => Except.ok (Program.CertifiedBatch.prepend target Point build correct index value
                  remaining tail) :
          Protocol Question Reply (Except (Program.CertifiedBatch.Stopped target (index :: remaining) Error)
            (Program.CertifiedBatch target (index :: remaining))))).run oracle).value = _
      rw [Protocol.bind_run_value, point_original]
      rw [Protocol.map_run_value,
        certifiedBatchProgress_original target Point build correct retainFailure point oracle expected
          point_original remaining]
      apply congrArg Except.ok
      apply Subtype.ext
      change build index (expected index) :: _ = _
      rewrite [correct]
      rfl

/-- Original point replies return the exact original ordered target items. -/
theorem certifiedBatch_original (target : Index → Item) (Point : Index → Type z)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → Protocol Question Reply (Except Error (Point index)))
    (oracle : Question → Reply) (expected : (index : Index) → Point index)
    (point_original : ∀ index, ((point index).run oracle).value = .ok (expected index))
    (indices : List Index) :
    ((certifiedBatch target Point build correct retainFailure point indices).run oracle).value =
      .ok ⟨indices.map target, rfl⟩ := by
  unfold certifiedBatch
  rw [Protocol.map_run_value,
    certifiedBatchProgress_original target Point build correct retainFailure point oracle expected
      point_original indices]

/-- Projecting the error preserves the complete trace of the progress-bearing batch. -/
theorem certifiedBatch_trace (target : Index → Item) (Point : Index → Type z)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → Protocol Question Reply (Except Error (Point index)))
    (indices : List Index) (oracle : Question → Reply) :
    ((certifiedBatch target Point build correct retainFailure point indices).run oracle).trace =
      ((certifiedBatchProgress target Point build correct retainFailure point indices).run oracle).trace := by
  unfold certifiedBatch
  rw [Protocol.map_run_trace]

end Purelib.Computation.Query.Protocol

namespace Purelib.Computation.Query.CheckedRecording

open Purelib.Computation.Query

variable {Index : Type u} {Item : Type v} {OuterQuestion : Type w} {OuterReply : Type x}
  {InnerQuestion : Type y} {InnerReply : Type z} {Transport : Type a} {Error : Type b}

/-- Execute a certified batch while retaining both recorded query domains.

The point procedure's transport error remains outside the recorded execution.
A point failure is retained as the value of that execution, including all
inner and outer exchanges through the failed occurrence. -/
@[expose] def certifiedBatchProgress (target : Index → Item) (Point : Index → Type c)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except Error (Point index))) :
    (indices : List Index) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except (Program.CertifiedBatch.Stopped target indices Error) (Program.CertifiedBatch target indices))
  | [] => CheckedRecording.pure (.ok ⟨[], rfl⟩)
  | index :: remaining => CheckedRecording.bind (point index) fun returned => match returned with
      | .error invalid => CheckedRecording.pure
          (.error (Program.CertifiedBatch.Stopped.initial target index remaining invalid))
      | .ok value => CheckedRecording.map
          (Program.CertifiedBatch.prependResult target Point build correct retainFailure index value remaining)
          (certifiedBatchProgress target Point build correct retainFailure point remaining)

/-- Matching point executions give the same complete recorded inner batch execution.

The hypothesis compares each actual point result and its ordered inner trace.
The conclusion retains the completed batch or stopped prefix and all point
exchanges through the first failure. -/
theorem certifiedBatchProgress_run (target : Index → Item) (Point : Index → Type c)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except Error (Point index)))
    (direct : (index : Index) → Protocol InnerQuestion InnerReply (Except Error (Point index)))
    (oracle : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (same : ∀ index, ((point index).run oracle).value = .ok ((direct index).run inner)) :
    ∀ indices : List Index,
      ((certifiedBatchProgress target Point build correct retainFailure point indices).run oracle).value =
        .ok ((Protocol.certifiedBatchProgress target Point build correct retainFailure direct indices).run inner)
  | [] => rfl
  | index :: remaining => by
      rw [certifiedBatchProgress, Protocol.certifiedBatchProgress]
      apply CheckedRecording.bind_run_agreement _ _ _ _ oracle inner (same index)
      cases result : ((direct index).run inner).value with
      | error invalid => rfl
      | ok value =>
          exact CheckedRecording.map_run_agreement _ _ _ oracle inner
            (certifiedBatchProgress_run target Point build correct retainFailure point direct oracle inner same
              remaining)

/-- Execute a checked batch and project its retained domain failure or actual completed items. -/
@[expose] def certifiedBatch (target : Index → Item) (Point : Index → Type c)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except Error (Point index))) (indices : List Index) :
    CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except Error (Program.CertifiedBatch target indices)) :=
  CheckedRecording.map (fun result => match result with
    | .error stopped => .error stopped.reason
    | .ok completed => .ok completed)
    (certifiedBatchProgress target Point build correct retainFailure point indices)

/-- Matching point executions preserve a projected batch's entire inner execution, including failures. -/
theorem certifiedBatch_run (target : Index → Item) (Point : Index → Type c)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except Error (Point index)))
    (direct : (index : Index) → Protocol InnerQuestion InnerReply (Except Error (Point index)))
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (same : ∀ index, ((point index).run outer).value = .ok ((direct index).run inner)) (indices : List Index) :
    ((certifiedBatch target Point build correct retainFailure point indices).run outer).value =
      .ok ((Protocol.certifiedBatch target Point build correct retainFailure direct indices).run inner) := by
  unfold certifiedBatch Protocol.certifiedBatch
  apply CheckedRecording.map_run_agreement
  exact certifiedBatchProgress_run target Point build correct retainFailure point direct outer inner same indices

/-- Point trace correspondence lifts to the complete batch, including its first stopped occurrence. -/
theorem certifiedBatchProgress_trace (target : Index → Item) (Point : Index → Type c)
    (build : (index : Index) → Point index → Item) (correct : ∀ index point, build index point = target index)
    (retainFailure : (index : Index) → Point index → Error → Error)
    (point : (index : Index) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except Error (Point index)))
    (direct : (index : Index) → Protocol InnerQuestion InnerReply (Except Error (Point index)))
    (oracle : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (translate : Basic.Exchange InnerQuestion InnerReply → Basic.Exchange OuterQuestion OuterReply)
    (same : ∀ index, ((point index).run oracle).value = .ok ((direct index).run inner))
    (sameTrace : ∀ index, ((point index).run oracle).trace = ((direct index).run inner).trace.map translate) :
    ∀ indices : List Index,
      ((certifiedBatchProgress target Point build correct retainFailure point indices).run oracle).trace =
        ((Protocol.certifiedBatchProgress target Point build correct retainFailure direct indices).run inner).trace.map
          translate
  | [] => rfl
  | index :: remaining => by
      rw [certifiedBatchProgress, Protocol.certifiedBatchProgress]
      apply CheckedRecording.bind_run_trace_agreement _ _ _ _ oracle inner translate (same index) (sameTrace index)
      cases result : ((direct index).run inner).value with
      | error invalid => rfl
      | ok value =>
          exact CheckedRecording.map_run_trace_agreement _ _ _ oracle inner translate
            (certifiedBatchProgress_trace target Point build correct retainFailure point direct oracle inner
              translate same sameTrace remaining)

end Purelib.Computation.Query.CheckedRecording

end
