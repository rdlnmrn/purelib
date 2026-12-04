module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Sum
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Mixed original-path branch transport

Each indexed occurrence retains either its whole forward comparison or its
whole descending reversal. A finite path constructs each corresponding branch
once and passes its saved final lift to the next occurrence.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Mixed

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {parameter : Rational} {Item : Type}

set_option genInjectivity false in
/-- An original indexed edge with its actual forward or descending certificate. -/
inductive Entry (edge : PolynomialEdge) (parameter : Rational) where
  /-- The complete forward comparison. -/
  | forward (comparison : Winding.Comparison edge parameter)
  /-- The complete descending reversal, retaining its original forward owner. -/
  | descending (reversal : Winding.Reversal edge parameter)

constructive_injectivity Entry

namespace Entry

/-- The original initial normalized direction for the chosen traversal. -/
@[expose] def initial {edge : PolynomialEdge} : Entry edge parameter → Direction parameter
  | .forward comparison => comparison.traversal.initial.direction
  | .descending reversal => reversal.initial

/-- The original terminal normalized direction for the chosen traversal. -/
@[expose] def terminal {edge : PolynomialEdge} : Entry edge parameter → Direction parameter
  | .forward comparison => comparison.traversal.terminal.direction
  | .descending reversal => reversal.terminal

/-- The actual signed crossing count for the chosen traversal. -/
@[expose] def crossings {edge : PolynomialEdge} : Entry edge parameter → Int
  | .forward comparison => comparison.traversal.crossings
  | .descending reversal => reversal.crossings

/-- The actual lifted displacement of the chosen traversal. -/
@[expose] def turn {edge : PolynomialEdge} : Entry edge parameter → Lifted parameter
  | .forward comparison => comparison.traversal.turn
  | .descending reversal => reversal.turn

/-- The actual branch type indexed by its original entry and supplied lift. -/
@[expose] def Transport {edge : PolynomialEdge} (entry : Entry edge parameter) (initial : Lifted parameter) : Type :=
  match entry with
  | .forward comparison => Path.Branch comparison.traversal initial
  | .descending reversal => Winding.Reversal.Branch reversal initial

namespace Transport

/-- Construct one branch using its retained certificate and actual initial ray. -/
@[expose] def prepare {edge : PolynomialEdge} (entry : Entry edge parameter) (initial : Lifted parameter)
    (meeting : initial.direction = entry.initial) : entry.Transport initial :=
  match entry with
  | .forward comparison => Path.Branch.ofComparison comparison initial meeting
  | .descending reversal => Winding.Reversal.Branch.ofInitial reversal initial meeting

/-- Read the saved final lift of an original branch. -/
@[expose] def final {edge : PolynomialEdge} {entry : Entry edge parameter} {initial : Lifted parameter} :
    entry.Transport initial → Lifted parameter :=
  match entry with
  | .forward _ => fun branch => Lifted.Branch.final branch
  | .descending _ => fun branch => Lifted.Branch.final branch

/-- The saved lift follows the original path's displacement. -/
theorem final_eq {edge : PolynomialEdge} {entry : Entry edge parameter} {initial : Lifted parameter}
    (branch : entry.Transport initial) : branch.final = Lifted.compose initial entry.turn := by
  cases entry with
  | forward comparison => exact Lifted.Branch.final_eq branch
  | descending reversal => exact Lifted.Branch.final_eq branch

/-- The saved lift reaches the original terminal normalized direction. -/
theorem terminal_eq {edge : PolynomialEdge} {entry : Entry edge parameter} {initial : Lifted parameter}
    (branch : entry.Transport initial) : branch.final.direction = entry.terminal := by
  cases entry with
  | forward comparison => exact Lifted.Branch.terminal_eq branch
  | descending reversal => exact Lifted.Branch.terminal_eq branch

/-- The saved winding adds the actual signed crossing count. -/
theorem winding_eq {edge : PolynomialEdge} {entry : Entry edge parameter} {initial : Lifted parameter}
    (branch : entry.Transport initial) : branch.final.winding = initial.winding + entry.crossings := by
  cases entry with
  | forward comparison => exact Lifted.Branch.winding_eq branch
  | descending reversal => exact Lifted.Branch.winding_eq branch

end Transport
end Entry

set_option genInjectivity false in
/-- An ordered chain of actual mixed-orientation branches.

Each occurrence retains the branch indexed by its original entry. The next
occurrence starts at the preceding branch's exact saved final lift.
-/
inductive Sequential {edges : Item → PolynomialEdge} (entries : ∀ item, Entry (edges item) parameter) :
    List Item → Lifted parameter → Type
  /-- The empty path retains its supplied lift. -/
  | nil (initial : Lifted parameter) : Sequential entries [] initial
  /-- Retain one original branch and its continuation from the saved lift. -/
  | cons {item : Item} {items : List Item} {initial : Lifted parameter}
      (head : (entries item).Transport initial)
      (tail : Sequential entries items head.final) : Sequential entries (item :: items) initial

constructive_injectivity Sequential

namespace Sequential

/-- Read the exact final saved lift. -/
@[expose] def final {edges : Item → PolynomialEdge} {entries : ∀ item, Entry (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} : Sequential entries items initial → Lifted parameter
  | .nil initial => initial
  | .cons _ tail => tail.final

/-- Prepare each branch once from actual normalized endpoint meetings. -/
@[expose] def prepare {edges : Item → PolynomialEdge} (entries : ∀ item, Entry (edges item) parameter)
    (items : List Item) (initial : Lifted parameter) {last : Direction parameter}
    (path : PathEndpoints (fun item => (entries item).initial) (fun item => (entries item).terminal)
      items initial.direction last) : Sequential entries items initial :=
  match items with
  | [] => .nil initial
  | item :: rest =>
    let head := Entry.Transport.prepare (entries item) initial path.cons_start
    .cons head (prepare entries rest head.final (path.cons_tail.castStart head.terminal_eq.symm))

/-- Concatenate actual chains at the saved intermediate lift. -/
@[expose] def append {edges : Item → PolynomialEdge} {entries : ∀ item, Entry (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (left : Sequential entries items initial)
    {more : List Item} (right : Sequential entries more left.final) : Sequential entries (items ++ more) initial :=
  match left with
  | .nil _ => right
  | .cons head tail => .cons head (tail.append right)

/-- Concatenation retains the right chain's final lift. -/
theorem append_final {edges : Item → PolynomialEdge} {entries : ∀ item, Entry (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (left : Sequential entries items initial)
    {more : List Item} (right : Sequential entries more left.final) : (left.append right).final = right.final := by
  induction left with
  | nil => rfl
  | cons head tail ih => exact ih right

/-- The final lift composes the exact displacements in occurrence order. -/
theorem final_eq {edges : Item → PolynomialEdge} {entries : ∀ item, Entry (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential entries items initial)
    (positive : 0 < parameter) : branches.final =
      Lifted.compose initial (Lifted.sum positive (fun item => (entries item).turn) items) := by
  induction branches with
  | nil initial => exact (Lifted.compose_zero positive initial).symm
  | cons head tail ih =>
    change tail.final = Lifted.compose _ (Lifted.compose _ _)
    rewrite [ih, head.final_eq, Lifted.compose_assoc]
    rfl

/-- The final winding reads the signed crossings in their original occurrence order. -/
theorem final_winding {edges : Item → PolynomialEdge} {entries : ∀ item, Entry (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential entries items initial) :
    branches.final.winding = (items.map (fun item => (entries item).crossings)).foldl Int.add initial.winding := by
  induction branches with
  | nil initial => rfl
  | cons head tail ih =>
    change tail.final.winding = (_ :: _).foldl Int.add _
    rewrite [ih, head.winding_eq]
    rfl

/-- The saved final lift projects to the last genuine endpoint. -/
theorem terminal_eq {edges : Item → PolynomialEdge} {entries : ∀ item, Entry (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential entries items initial)
    {last : Direction parameter}
    (path : PathEndpoints (fun item => (entries item).initial) (fun item => (entries item).terminal)
      items initial.direction last) : branches.final.direction = last := by
  induction branches with
  | nil initial => exact path.nil_eq
  | cons head tail ih => exact ih (path.cons_tail.castStart head.terminal_eq.symm)

/-- The final lift combines the actual last direction and ordered signed crossing fold. -/
theorem final_readback {edges : Item → PolynomialEdge} {entries : ∀ item, Entry (edges item) parameter}
    {items : List Item} {initial : Lifted parameter} (branches : Sequential entries items initial)
    (positive : 0 < parameter) {last : Direction parameter}
    (path : PathEndpoints (fun item => (entries item).initial) (fun item => (entries item).terminal)
      items initial.direction last) :
    branches.final = Lifted.compose (Lifted.positiveTurn positive last)
      (Lifted.integerTurns positive
        ((items.map (fun item => (entries item).crossings)).foldl Int.add initial.winding)) := by
  rewrite [Lifted.compose_integerTurns]
  apply Lifted.ext
  · exact branches.terminal_eq path
  · change branches.final.winding = 0 + _
    have reading := branches.final_winding
    omega0

end Sequential
end Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Mixed
