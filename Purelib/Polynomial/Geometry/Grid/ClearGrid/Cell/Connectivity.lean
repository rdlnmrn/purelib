module

public import Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell.Neighbors
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Data.List.Membership

/-! # Connectivity of the original rectangular clear-grid cells -/

namespace Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid.ClearGrid
open Purelib.Polynomial.Geometry.Grid.CellBoundary.Cell (intervals_mem)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)

/-- A property shared by consecutive intervals holds throughout their original ordered interval bank. -/
private theorem interval_connected {Line : Type} {key : Line → Rational}
    (holds : Interval key → Prop) :
    ∀ (lines : List Line) (ordered : lines.Pairwise (fun first last => key first < key last)),
      (∀ left ∈ Interval.adjacent lines ordered, ∀ right ∈ Interval.adjacent lines ordered,
        key left.upper = key right.lower → (holds left ↔ holds right)) →
      ∀ left ∈ Interval.adjacent lines ordered, ∀ right ∈ Interval.adjacent lines ordered,
        holds left ↔ holds right
  | [], _, _, _, member, _, _ => nomatch member
  | [_], _, _, _, member, _, _ => nomatch member
  | [lower, upper], ordered, _, left, leftMember, right, rightMember => by
      let only : Interval key :=
        ⟨lower, upper, (List.pairwise_cons.mp ordered).1 upper List.mem_cons_self⟩
      have readLeft : left = only := Membership.mem_singleton.mp leftMember
      have readRight : right = only := Membership.mem_singleton.mp rightMember
      exact (readLeft.trans readRight.symm) ▸ Iff.rfl
  | lower :: middle :: upper :: tail, ordered, crosses, left, leftMember, right, rightMember => by
      let rest := middle :: upper :: tail
      let restOrder := (List.pairwise_cons.mp ordered).2
      let head : Interval key :=
        ⟨lower, middle, (List.pairwise_cons.mp ordered).1 middle List.mem_cons_self⟩
      let next : Interval key :=
        ⟨middle, upper, (List.pairwise_cons.mp restOrder).1 upper List.mem_cons_self⟩
      let word := Interval.adjacent rest restOrder
      have nextMember : next ∈ word := List.mem_cons_self
      have tailMem (interval : Interval key) (member : interval ∈ word) :
          interval ∈ Interval.adjacent (lower :: middle :: upper :: tail) ordered :=
        List.mem_cons_of_mem head member
      have after := interval_connected holds rest restOrder
        (fun first firstMem last lastMem same => crosses first (tailMem first firstMem)
          last (tailMem last lastMem) same)
      have bridge := crosses head List.mem_cons_self next (tailMem next nextMember) rfl
      have fromHead (interval : Interval key) (member : interval ∈ head :: word) :
          holds head ↔ holds interval := by
        cases Membership.mem_cons.mp member with
        | inl same => exact same.symm ▸ Iff.rfl
        | inr retained => exact bridge.trans (after next nextMember interval retained)
      exact (fromHead left leftMember).symm.trans (fromHead right rightMember)

/-- Propagate a property across the complete original grid by actual right and top cell seams.

A horizontal run keeps the source vertical interval. A vertical run keeps
the target horizontal interval. Every intermediate cell uses original
axis intervals, and every seam retains the original shared endpoint and
both transverse coordinates.
-/
public theorem connected {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (grid : ClearGrid polynomial ambient) (holds : Cell polynomial ambient → Prop)
    (cross : ∀ first ∈ grid.cells, ∀ last ∈ grid.cells, ∀ side : GridSide,
      side.Matches first.box last.box → (holds first ↔ holds last))
    (start : Cell polynomial ambient) (startMember : start ∈ grid.cells) (initial : holds start)
    (finish : Cell polynomial ambient) (finishMember : finish ∈ grid.cells) : holds finish := by
  have startAxis := intervals_mem start startMember
  have finishAxis := intervals_mem finish finishMember
  let horizontal (interval : Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient))) :=
    (⟨interval, start.vertical⟩ : Cell polynomial ambient)
  let vertical (interval : Interval (HorizontalLine.coordinate (polynomial := polynomial) (ambient := ambient))) :=
    (⟨finish.horizontal, interval⟩ : Cell polynomial ambient)
  have alongHorizontal := interval_connected (fun interval => holds (horizontal interval))
    grid.vertical grid.vertical_ordered
    (fun first firstMem last lastMem same =>
      cross (horizontal first) (mem_of_intervals first start.vertical firstMem startAxis.2)
        (horizontal last) (mem_of_intervals last start.vertical lastMem startAxis.2)
        .right ⟨rfl, rfl, same⟩)
  have alongVertical := interval_connected (fun interval => holds (vertical interval))
    grid.horizontal grid.horizontal_ordered
    (fun first firstMem last lastMem same =>
      cross (vertical first) (mem_of_intervals finish.horizontal first finishAxis.1 firstMem)
        (vertical last) (mem_of_intervals finish.horizontal last finishAxis.1 lastMem)
        .top ⟨rfl, rfl, same⟩)
  have intermediate := (alongHorizontal start.horizontal startAxis.1 finish.horizontal finishAxis.1).mp initial
  exact (alongVertical start.vertical startAxis.2 finish.vertical finishAxis.2).mp intermediate

end Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell
