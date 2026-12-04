module

public import Purelib.Riemann.Paths.OwnerTracePath.Split.Links
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Riemann.Paths.OwnerTracePath
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Tactic.QuotientFreeOmega

/-! # Literal bounded occurrences of whole signed Owner links

An occurrence retains the two whole original Owner roles in addition to
their points and the complete link. It is determined by the supplied path
constructor and position, never by coordinate or sampled-root equality.
-/

public section

namespace Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner)

variable {polynomial : CoefficientPolynomial}

/-- A literal link occurrence keeps its exact two points, whole signed Owners and complete original link. -/
@[expose] def Occurs {source target : Canonical}
    {left : Owner (polynomial.eval source)} {right : Owner (polynomial.eval target)}
    (link : OwnerLink polynomial source target left right) :
    {start finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {last : Owner (polynomial.eval finish)} → OwnerPath polynomial start first finish last → Nat → Prop
  | _, _, _, _, .nil _ _, _ => False
  | start, _, first, _, .cons (middle := middle) (center := center) head _tail, 0 =>
      source = start ∧ target = middle ∧ HEq left first ∧ HEq right center ∧ HEq link head
  | _, _, _, _, .cons _ tail, index + 1 => Occurs link tail index
termination_by structural _ _ _ _ path _ => path

/-- The actual complete head is present with both of its SAME whole signed Owner roles. -/
theorem Occurs.head {start middle finish : Canonical}
    {first : Owner (polynomial.eval start)} {center : Owner (polynomial.eval middle)}
    {last : Owner (polynomial.eval finish)} (link : OwnerLink polynomial start middle first center)
    (tail : OwnerPath polynomial middle center finish last) :
    Occurs link (.cons link tail) 0 := ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- Every original occurrence is bounded by the literal retained constructor count, including stationary links. -/
theorem Occurs.bounded {source target : Canonical}
    {left : Owner (polynomial.eval source)} {right : Owner (polynomial.eval target)}
    (link : OwnerLink polynomial source target left right) :
    {start finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {last : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start first finish last) →
    (index : Nat) → Occurs link path index → index < path.vertices.length
  | _, _, _, _, .nil _ _, _, absent => False.elim absent
  | _, _, _, _, .cons _ _, 0, _ => Nat.zero_lt_succ _
  | _, _, _, _, .cons _ tail, index + 1, present => Nat.succ_lt_succ (Occurs.bounded link tail index present)
termination_by structural _ _ _ _ path _ _ => path

/-- One literal position fixes both original whole signed Owner roles and the SAME complete link. -/
theorem Occurs.unique : {source target nextSource nextTarget : Canonical} →
    {left : Owner (polynomial.eval source)} → {right : Owner (polynomial.eval target)} →
    {nextLeft : Owner (polynomial.eval nextSource)} → {nextRight : Owner (polynomial.eval nextTarget)} →
    (link : OwnerLink polynomial source target left right) →
    (next : OwnerLink polynomial nextSource nextTarget nextLeft nextRight) →
    {start finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {last : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start first finish last) →
    (index : Nat) → Occurs link path index → Occurs next path index →
      source = nextSource ∧ target = nextTarget ∧ HEq left nextLeft ∧ HEq right nextRight ∧ HEq link next
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil _ _, _, absent, _ => False.elim absent
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .cons _ _, 0, first, second =>
      ⟨first.1.trans second.1.symm, first.2.1.trans second.2.1.symm,
        first.2.2.1.trans second.2.2.1.symm, first.2.2.2.1.trans second.2.2.2.1.symm,
        first.2.2.2.2.trans second.2.2.2.2.symm⟩
  | _, _, _, _, _, _, _, _, link, next, _, _, _, _, .cons _ tail, index + 1, first, second =>
      Occurs.unique link next tail index first second
termination_by structural _ _ _ _ _ _ _ _ _ _ _ _ _ _ path _ _ _ => path

/-- Appending a GIVEN suffix retains the SAME complete original prefix link at its unchanged constructor position. -/
theorem Occurs.append_left {source target : Canonical}
    {left : Owner (polynomial.eval source)} {right : Owner (polynomial.eval target)}
    (link : OwnerLink polynomial source target left right) :
    {start middle finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {center : Owner (polynomial.eval middle)} → {last : Owner (polynomial.eval finish)} →
    (before : OwnerPath polynomial start first middle center) →
    (after : OwnerPath polynomial middle center finish last) → (index : Nat) →
    Occurs link before index → Occurs link (before.append after) index
  | _, _, _, _, _, _, .nil _ _, _, _, absent => False.elim absent
  | _, _, _, _, _, _, .cons _ _, _, 0, present => present
  | _, _, _, _, _, _, .cons _ tail, after, index + 1, present =>
      Occurs.append_left link tail after index present
termination_by structural _ _ _ _ _ _ before _ _ _ => before

/-- Exact scalar index transport preserves the SAME full signed link occurrence. -/
theorem Occurs.index {source target start finish : Canonical}
    {left : Owner (polynomial.eval source)} {right : Owner (polynomial.eval target)}
    {first : Owner (polynomial.eval start)} {last : Owner (polynomial.eval finish)}
    {link : OwnerLink polynomial source target left right} {path : OwnerPath polynomial start first finish last}
    {index next : Nat} (same : index = next) (present : Occurs link path index) : Occurs link path next := by
  cases same
  exact present

/-- Appending a GIVEN prefix retains each SAME suffix link with its exact original prefix-length offset. -/
theorem Occurs.append_right {source target : Canonical}
    {left : Owner (polynomial.eval source)} {right : Owner (polynomial.eval target)}
    (link : OwnerLink polynomial source target left right) :
    {start middle finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {center : Owner (polynomial.eval middle)} → {last : Owner (polynomial.eval finish)} →
    (before : OwnerPath polynomial start first middle center) →
    (after : OwnerPath polynomial middle center finish last) → (index : Nat) →
    Occurs link after index → Occurs link (before.append after) (before.vertices.length + index)
  | _, _, _, _, _, _, .nil _ _, after, index, present =>
      Occurs.index (Nat.zero_add index).symm present
  | _, _, _, _, _, _, .cons head tail, after, index, present => by
      have previous := Occurs.append_right link tail after index present
      have retained : Occurs link ((OwnerPath.cons head tail).append after)
          ((tail.vertices.length + index) + 1) := previous
      exact Occurs.index (by omega0 : (tail.vertices.length + index) + 1 =
        (tail.vertices.length + 1) + index) retained
termination_by structural _ _ _ _ _ _ before _ _ _ => before

/-- The original bounded link reader has its literal signed occurrence, with no Owner identity inferred from points. -/
theorem linkAt_occurs : {start finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {last : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start first finish last) →
    (index : Fin path.vertices.length) → Occurs (path.linkAt index) path index.val
  | _, _, _, _, .nil _ _, index => Fin.elim0 index
  | _, _, _, _, .cons link tail, index => by
      refine Fin.cases ?_ (fun following => ?_) index
      · exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, heq_of_eq (linkAt_zero link tail)⟩
      · have previous := linkAt_occurs tail following
        have same : (OwnerPath.cons link tail).linkAt following.succ = tail.linkAt following :=
          eq_of_heq (linkAt_succ link tail following)
        exact Eq.mpr (congrArg (fun selected : LinkAt tail following => Occurs selected tail following.val) same)
          previous
termination_by structural _ _ _ _ path _ => path

end Purelib.Riemann.Paths.OwnerTracePath.OwnerPath

end
