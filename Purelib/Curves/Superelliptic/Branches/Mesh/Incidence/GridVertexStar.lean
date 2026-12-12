module

public import Purelib.Curves.Superelliptic.Branches.Mesh
public import Purelib.Polynomial.Geometry.Grid.CellContacts
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Curves.Superelliptic.Branches.Punctures.Location
import Purelib.Geometry.Rational.Box.Separation

/-! # Regular coarse-cell side paths at the same original coordinate -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Polynomial.Geometry.Grid.VertexCellSteps (IncidentCell)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank}

/-- A coarse step retains the source and opposite signed side, both reading the same full interval. -/
public abbrev GridVertexStep (faces : PuncturedFaces bank) (point : Canonical)
    (first last : Fin faces.regulars.length) : Prop :=
  first = last ∨ ∃ side : GridSide, (faces.regularAt first).cell.OnSide point side ∧
    side.opposite.start (faces.regularAt last).cell.box = side.finish (faces.regularAt first).cell.box ∧
    side.opposite.finish (faces.regularAt last).cell.box = side.start (faces.regularAt first).cell.box

/-- Two original cells with the same retained axis interval have no contact flag on that axis. -/
private theorem same_axis {Input : Type} {key : Input → Purelib.Data.Rat.Fraction.Rational}
    {first last : Purelib.Polynomial.Geometry.Grid.ClearGrid.Interval key}
    {point : Purelib.Data.Rat.Fraction.Rational}
    (contact : Purelib.Polynomial.Geometry.Grid.AxisNeighbors.Contact first last point) (equal : first = last) :
    contact.val = none := by
  cases selected : contact.val with
  | none => rfl
  | some direction =>
    cases direction with
    | false =>
      have reads := contact.forward selected
      have ends : key first.upper = key first.lower := reads.1.trans (reads.2.symm.trans
        (congrArg (fun interval => key interval.lower) equal.symm))
      exact (ne_of_gt first.ordered ends).elim
    | true =>
      have reads := contact.backward selected
      have ends : key first.upper = key first.lower :=
        (congrArg (fun interval => key interval.upper) equal).trans (reads.2.trans reads.1.symm)
      exact (ne_of_gt first.ordered ends).elim

/-- A pair with one no-contact flag determines a bounded equality or one complete side crossing. -/
private theorem aligned_step (first last : Fin faces.regulars.length) (point : Canonical)
    (contact : Cell.Contacts (faces.regularAt first).cell (faces.regularAt last).cell point)
    (aligned : contact.1.val = none ∨ contact.2.val = none) : faces.GridVertexStep point first last := by
  rcases aligned with horizontal | vertical
  · cases vertical : contact.2.val with
    | none => exact .inl (faces.position_eq_of_cell first last
        (congrArg₂ Cell.mk (contact.1.same horizontal) (contact.2.same vertical)))
    | some direction =>
      cases direction with
      | false => exact .inr ⟨.top, (contact.2.forward vertical).1.symm, contact.top_bottom horizontal vertical⟩
      | true => exact .inr ⟨.bottom, (contact.2.backward vertical).1.symm, contact.bottom_top horizontal vertical⟩
  · cases horizontal : contact.1.val with
    | none => exact .inl (faces.position_eq_of_cell first last
        (congrArg₂ Cell.mk (contact.1.same horizontal) (contact.2.same vertical)))
    | some direction =>
      cases direction with
      | false => exact .inr ⟨.right, (contact.1.forward horizontal).1.symm, contact.right_left horizontal vertical⟩
      | true => exact .inr ⟨.left, (contact.1.backward horizontal).1.symm, contact.left_right horizontal vertical⟩

/-- Retained corner incidences that share an original axis interval give a regular side step. -/
private theorem corner_step (first last : Fin faces.regulars.length) (point : Canonical)
    (firstAt : (faces.regularAt first).cell.IsCorner point) (lastAt : (faces.regularAt last).cell.IsCorner point)
    (aligned : (faces.regularAt first).cell.horizontal = (faces.regularAt last).cell.horizontal ∨
      (faces.regularAt first).cell.vertical = (faces.regularAt last).cell.vertical) :
    faces.GridVertexStep point first last := by
  let contact := Cell.contactAt (faces.regularAt first).cell (faces.regularAt last).cell
    (faces.regularAt first).member (faces.regularAt last).member point firstAt.contains lastAt.contains
  exact aligned_step first last point contact
    (aligned.elim (fun same => .inl (same_axis contact.1 same)) (fun same => .inr (same_axis contact.2 same)))

/-- Two retained branch cells containing the same point are the same original cell. -/
private theorem hole_equal (first last : Fin faces.holes.length) (point : Canonical)
    (firstAt : (faces.holes[first.val]'first.isLt).cell.box.Contains point)
    (lastAt : (faces.holes[last.val]'last.isLt).cell.box.Contains point) :
    (faces.holes[first.val]'first.isLt).cell = (faces.holes[last.val]'last.isLt).cell := by
  let left := faces.holes[first.val]'first.isLt
  let right := faces.holes[last.val]'last.isLt
  by_cases same : left.index = right.index
  · exact left.cell_eq.trans ((congrArg bank.cell same).trans right.cell_eq.symm)
  · have separated := bank.cells_separated left.index right.index same
    exact (separated.points_ne (left.cell_eq ▸ firstAt) (right.cell_eq ▸ lastAt) rfl).elim

/-- Three actual regular cells around the same original coordinate determine at most two signed side steps.

Equal cells and true shared sides use the original axis contact. For a
coarse corner, the two Cartesian mixed cells are on the same original
clear grid. Positive separation of the saved branch cells ensures one
mixed position remains in the actual regular-face bank.
-/
public theorem regular_vertex_steps (faces : PuncturedFaces bank) (point : Canonical)
    (first last : Fin faces.regulars.length) (firstAt : (faces.regularAt first).cell.box.Contains point)
    (lastAt : (faces.regularAt last).cell.box.Contains point) :
    ∃ middle : Fin faces.regulars.length,
      faces.GridVertexStep point first middle ∧ faces.GridVertexStep point middle last := by
  let left := (faces.regularAt first).cell
  let right := (faces.regularAt last).cell
  let leftMember := (faces.regularAt first).member
  let rightMember := (faces.regularAt last).member
  let contact := Cell.contactAt left right leftMember rightMember point firstAt lastAt
  cases horizontal : contact.1.val with
  | none => exact ⟨first, .inl rfl, aligned_step first last point contact (.inl horizontal)⟩
  | some x =>
    cases vertical : contact.2.val with
    | none => exact ⟨first, .inl rfl, aligned_step first last point contact (.inr vertical)⟩
    | some y =>
      let incident := contact.incidents leftMember rightMember x y horizontal vertical
      let firstMix := incident.1.mix incident.2
      let lastMix := incident.2.mix incident.1
      have leftAt : left.IsCorner point := incident.1.corner
      have rightAt : right.IsCorner point := incident.2.corner
      cases faces.locate firstMix.cell firstMix.member with
      | regular middle read =>
        have middleAt : (faces.regularAt middle).cell.IsCorner point := read.symm ▸ firstMix.corner
        exact ⟨middle, corner_step first middle point leftAt middleAt
          (.inl (congrArg (fun cell => cell.horizontal) read).symm),
          corner_step middle last point middleAt rightAt (.inr (congrArg (fun cell => cell.vertical) read))⟩
      | hole firstHole firstRead =>
        cases faces.locate lastMix.cell lastMix.member with
        | regular middle read =>
          have middleAt : (faces.regularAt middle).cell.IsCorner point := read.symm ▸ lastMix.corner
          exact ⟨middle, corner_step first middle point leftAt middleAt
            (.inr (congrArg (fun cell => cell.vertical) read).symm),
            corner_step middle last point middleAt rightAt (.inl (congrArg (fun cell => cell.horizontal) read))⟩
        | hole lastHole lastRead =>
          have equal := hole_equal (faces := faces) firstHole lastHole point
            (firstRead.symm ▸ firstMix.corner.contains) (lastRead.symm ▸ lastMix.corner.contains)
          have mixed := firstRead.symm.trans (equal.trans lastRead)
          have actual : firstMix.cell = right := congrArg₂ Cell.mk (congrArg (fun cell => cell.horizontal) mixed) rfl
          exact ((faces.regularAt last).unassigned (faces.holes[firstHole.val]'firstHole.isLt).index
            (actual.symm.trans (firstRead.symm.trans (faces.holes[firstHole.val]'firstHole.isLt).cell_eq))).elim

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
