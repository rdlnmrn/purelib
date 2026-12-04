module

public import Purelib.Polynomial.Geometry.Grid.CellContacts
import Purelib.Polynomial.Geometry.Grid.CellCorners
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic

/-! # Original perimeter connectors between contacting grid cells

A common contained point determines a same-cell, shared-side or corner
contact using the retained adjacent intervals. An actual common corner
then connects the two original lower-left anchors by their retained
counterclockwise perimeter prefixes. No root or face model is selected.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell.Contacts

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}
variable {grid : ClearGrid polynomial ambient}
variable {first second : Cell polynomial ambient} {point : Canonical}

/-- Select actual corner occurrences shared by the two original contacting cells.

Same cells retain their common lower-left anchor. A true side contact
retains its lower or left shared endpoint. A two-axis contact retains the
actual common point and its original finite corner selections.
-/
def commonCorner (contact : Contacts first second point) :
    {corners : Fin 4 × Fin 4 // first.cornerPoint corners.1 = second.cornerPoint corners.2} := by
  cases horizontal : contact.1.val with
  | none =>
      cases vertical : contact.2.val with
      | none =>
          have same := contact.sides_spec
          unfold sides at same
          rewrite [horizontal, vertical] at same
          exact ⟨⟨0, 0⟩, congrArg (fun cell : Cell polynomial ambient => cell.cornerPoint 0) same⟩
      | some direction =>
          have sameX := contact.1.same horizontal
          cases direction with
          | false =>
              have y := contact.2.forward vertical
              refine ⟨⟨3, 0⟩, ?_⟩
              rewrite [first.cornerPoint_three, second.cornerPoint_zero]
              apply Data.Gaussian.Basic.ext
              · exact congrArg (fun interval => interval.lower.coordinate) sameX
              · exact y.1.trans y.2.symm
          | true =>
              have y := contact.2.backward vertical
              refine ⟨⟨0, 3⟩, ?_⟩
              rewrite [first.cornerPoint_zero, second.cornerPoint_three]
              apply Data.Gaussian.Basic.ext
              · exact congrArg (fun interval => interval.lower.coordinate) sameX
              · exact y.1.trans y.2.symm
  | some direction =>
      cases vertical : contact.2.val with
      | none =>
          have sameY := contact.2.same vertical
          cases direction with
          | false =>
              have x := contact.1.forward horizontal
              refine ⟨⟨1, 0⟩, ?_⟩
              rewrite [first.cornerPoint_one, second.cornerPoint_zero]
              apply Data.Gaussian.Basic.ext
              · exact x.1.trans x.2.symm
              · exact congrArg (fun interval => interval.lower.coordinate) sameY
          | true =>
              have x := contact.1.backward horizontal
              refine ⟨⟨0, 1⟩, ?_⟩
              rewrite [first.cornerPoint_zero, second.cornerPoint_one]
              apply Data.Gaussian.Basic.ext
              · exact x.1.trans x.2.symm
              · exact congrArg (fun interval => interval.lower.coordinate) sameY
      | some otherDirection =>
          have both := contact.corners direction otherDirection horizontal vertical
          let left := first.chooseCorner point both.1
          let right := second.chooseCorner point both.2
          exact ⟨⟨left.val, right.val⟩, left.property.symm.trans right.property⟩

/-- Join the two actual cell anchors through their selected original common corner.

Each original perimeter prefix is computed once. Only the second whole
walk is endpoint-transported and reversed. Every emitted grid edge keeps
its original line and interval payload, including the empty same-cell case.
-/
@[expose] def anchorWalk (contact : Contacts first second point)
    (firstMember : first ∈ grid.cells) (secondMember : second ∈ grid.cells) :
    Walks.Walk grid first.box.anchor second.box.anchor :=
  let corners := contact.commonCorner
  let front := first.cornerPrefix firstMember corners.val.1
  let back := second.cornerPrefix secondMember corners.val.2
  have common : front.1 = back.1 :=
    (first.cornerPrefix_point firstMember corners.val.1).trans
      (corners.property.trans (second.cornerPrefix_point secondMember corners.val.2).symm)
  front.2.append (back.2.castEndpoints rfl common.symm).reverse

end Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell.Contacts
