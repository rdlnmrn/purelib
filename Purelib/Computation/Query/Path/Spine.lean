module

public import Purelib.Computation.Query.Path
import Purelib.Data.List.Append

/-! # Chronological request occurrences with a retained observation between consecutive replies -/

public section

namespace Purelib.Computation.Query.Path

universe u v w x

variable {Request : Type u} {Reply : Type v} {Occurrence : Type w} {Observation : Type x}

/-- A finite request path whose occurrences agree on the preceding path and exposed observation.

Each step retains the caller's original occurrence and complete reply. The projection selects the part of
the preceding reply required by the next occurrence, such as the exact emitted word. -/
inductive Spine (question : Occurrence → Question Request) (answer : Occurrence → Reply)
    (previous : Occurrence → Observation) (exposed : Reply → Observation) :
    List Request → Reply → List Occurrence → List Request → Reply → Prop where
  /-- An empty execution retains its path and complete reply. -/
  | nil (path : List Request) (reply : Reply) : Spine question answer previous exposed path reply [] path reply
  /-- The next occurrence follows the preceding path and retains the exact exposed observation. -/
  | cons (occurrence : Occurrence) (path : List Request) (reply : Reply)
      (questionEq : (question occurrence).previous = path) (observationEq : previous occurrence = exposed reply)
      {remaining : List Occurrence} {endPath : List Request} {endReply : Reply}
      (tail : Spine question answer previous exposed (question occurrence).path (answer occurrence)
        remaining endPath endReply) :
      Spine question answer previous exposed path reply (occurrence :: remaining) endPath endReply

namespace Spine

variable {question : Occurrence → Question Request} {answer : Occurrence → Reply}
    {previous : Occurrence → Observation} {exposed : Reply → Observation}
    {path endPath : List Request} {reply endReply : Reply} {occurrences : List Occurrence}

/-- The chronological path grows by exactly the number of retained occurrences. -/
theorem length_path (spine : Spine question answer previous exposed path reply occurrences endPath endReply) :
    endPath.length = path.length + occurrences.length := by
  induction spine with
  | nil path _ => exact (Nat.add_zero path.length).symm
  | cons occurrence path _ questionEq _ _ induction =>
      have questionLength : (question occurrence).path.length = path.length + 1 := by
        change ((question occurrence).previous ++ [_]).length = _
        rewrite [Purelib.Data.List.Append.length_append, questionEq]
        rfl
      exact induction.trans ((congrArg (fun count => count + _) questionLength).trans
        ((Nat.add_assoc _ _ _).trans (congrArg (fun count => path.length + count) (Nat.add_comm _ _))))

/-- Append an occurrence to the retained final path and reply. -/
theorem append (spine : Spine question answer previous exposed path reply occurrences endPath endReply)
    (occurrence : Occurrence) (questionEq : (question occurrence).previous = endPath)
    (observationEq : previous occurrence = exposed endReply) :
    Spine question answer previous exposed path reply (occurrences ++ [occurrence])
      (question occurrence).path (answer occurrence) := by
  induction spine with
  | nil path reply => exact .cons occurrence path reply questionEq observationEq (.nil _ _)
  | cons earlier path reply earlierQuestion earlierObservation tail induction =>
      exact .cons earlier path reply earlierQuestion earlierObservation (induction questionEq observationEq)

end Spine
end Purelib.Computation.Query.Path
