module

meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Recorded query exchanges and executions

An exchange retains one displayed query and its reply. An execution retains its
returned value and complete ordered trace, including repeated query occurrences.
The oracle agreement predicate constrains exactly those recorded replies.
-/

public section

namespace Purelib.Computation.Query.Basic

universe u v w x y

set_option genInjectivity false in
/-- One query and its recorded reply.

The two fields retain their supplied carrier types and values. Their constructor
certificates compare the query and reply separately without changing the record. -/
structure Exchange (Query : Type u) (Reply : Type v) where
  /-- The query issued at this position. -/ query : Query
  /-- The reply recorded for this query occurrence. -/ reply : Reply

constructive_injectivity Exchange

/-- An ordered finite list of query-and-reply exchanges.

The list retains the original occurrence order and repeated queries. Each entry
keeps its query and reply in the same nominal exchange carrier. -/
abbrev Trace (Query : Type u) (Reply : Type v) := List (Exchange Query Reply)

namespace Trace

/-- Project each recorded reply in order, stopping at the first rejected occurrence.

Every accepted exchange retains its original query. A rejection returns the
actual projection error instead of a partial successful trace. -/
@[expose] def projectChecked {Query : Type u} {Reply : Type v} {Output : Type w} {Error : Type x}
    (project : Reply → Except Error Output) : Trace Query Reply → Except Error (Trace Query Output)
  | [] => .ok []
  | exchange :: remaining => match project exchange.reply with
    | .error failure => .error failure
    | .ok reply => (projectChecked project remaining).map fun tail => ⟨exchange.query, reply⟩ :: tail

end Trace

set_option genInjectivity false in
/-- A returned value together with the finite trace that produced it.

The value and ordered trace are retained directly. Constructor certificates
compare these same fields without dropping any recorded query occurrence. -/
structure Execution (Query : Type u) (Reply : Type v) (Value : Type w) where
  /-- The returned value. -/ value : Value
  /-- The complete ordered trace of recorded exchanges. -/ trace : Trace Query Reply

constructive_injectivity Execution

namespace Execution

/-- Project the replies of a recorded execution while retaining its returned value.

The complete ordered trace is projected by the supplied check; a rejected
occurrence returns its actual error. -/
@[expose] def projectChecked {Query : Type u} {Reply : Type v} {Output : Type w}
    {Error : Type x} {Value : Type y} (project : Reply → Except Error Output)
    (execution : Execution Query Reply Value) : Except Error (Execution Query Output Value) :=
  (Trace.projectChecked project execution.trace).map fun trace => ⟨execution.value, trace⟩

/-- Executions agree when their original returned values and ordered traces agree separately. -/
theorem ext {Query : Type u} {Reply : Type v} {Value : Type w}
    {left right : Execution Query Reply Value}
    (valueEq : left.value = right.value) (traceEq : left.trace = right.trace) : left = right := by
  cases left
  cases right
  cases valueEq
  cases traceEq
  rfl

end Execution

/-- An oracle agrees with every recorded reply in a finite trace.

Only query occurrences in the trace constrain the oracle. Repeated occurrences
must all receive their recorded replies; unqueried inputs remain unrestricted. -/
@[expose] def Answers {Query : Type u} {Reply : Type v} (oracle : Query → Reply)
    (trace : Trace Query Reply) : Prop :=
  ∀ entry ∈ trace, oracle entry.query = entry.reply

end Purelib.Computation.Query.Basic
