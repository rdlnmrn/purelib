module

public import Purelib.Polynomial.Geometry.Grid.CellContacts.Routes
public import Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding
import Purelib.Polynomial.Geometry.Grid.Winding
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Box.Hull
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Roots.Continuation

/-! # Winding of actual contact-anchor connectors

The same two original cleared cells determine a common corner and the
retained perimeter prefixes. A single actual box route in their overlap
identifies the two endpoint potential differences. Thus the connector
carries the exact difference of the two relative cell potentials.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding.ClearBoxPaths (windingPotential)

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}
variable {grid : ClearGrid polynomial ambient}

/-- Read the original winding potential relative to the same cell's actual anchor. -/
@[expose] def relativePotential (cell : Cell polynomial ambient) (point : Canonical) : Int :=
  windingPotential polynomial cell.box point - windingPotential polynomial cell.box cell.box.anchor

/-- Each literal corner lies in its original closed cell box. -/
theorem cornerPoint_inside (cell : Cell polynomial ambient) :
    ∀ corner, cell.box.Contains (cell.cornerPoint corner) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun index => Fin.elim0 index))))
  · rewrite [cell.cornerPoint_zero]
    exact cell.box.contains_anchor
  · have index : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := Fin.ext (by decide +kernel)
    rewrite [index, cell.cornerPoint_one]
    exact ⟨cell.box.x_valid, le_refl _, le_refl _, cell.box.y_valid⟩
  · have index : (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 := Fin.ext (by decide +kernel)
    rewrite [index, cell.cornerPoint_two]
    exact ⟨cell.box.x_valid, le_refl _, cell.box.y_valid, le_refl _⟩
  · have index : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 := Fin.ext (by decide +kernel)
    rewrite [index, cell.cornerPoint_three]
    exact ⟨le_refl _, cell.box.x_valid, cell.box.y_valid, le_refl _⟩

/-- Every retained vertex of the actual perimeter prefix stays in the same cell. -/
theorem cornerPrefix_inside (cell : Cell polynomial ambient) (member : cell ∈ grid.cells) :
    ∀ corner, ClearPath.InBox cell.box (cell.cornerPrefix member corner).2.path := by
  have first := cell.cornerPoint_inside 1
  have second := cell.cornerPoint_inside 2
  have third := cell.cornerPoint_inside 3
  rewrite [cell.cornerPoint_one] at first
  rewrite [cell.cornerPoint_two] at second
  rewrite [cell.cornerPoint_three] at third
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun index => Fin.elim0 index))))
  · exact cell.box.contains_anchor
  · exact ⟨cell.box.contains_anchor, first⟩
  · exact ⟨cell.box.contains_anchor, first, second⟩
  · exact ⟨cell.box.contains_anchor, first, second, third⟩

/-- The original perimeter prefix reads the endpoint difference of the same cell potential. -/
theorem cornerPrefix_winding (cell : Cell polynomial ambient) (member : cell ∈ grid.cells)
    (clearance : RegionClearance polynomial cell.box) (degreePositive : 0 < polynomial.natDegree)
    (corner : Fin 4) :
    PreparedPathWinding.ClearPath.rawWinding (cell.cornerPrefix member corner).2.path =
      windingPotential polynomial cell.box (cell.cornerPoint corner) -
        windingPotential polynomial cell.box cell.box.anchor :=
  (ClearBoxPathWinding.ClearPath.rawWinding_eq_potential clearance degreePositive
    (cell.cornerPrefix member corner).2.path (cell.cornerPrefix_inside member corner)).trans
      (congrArg (fun point => windingPotential polynomial cell.box point -
        windingPotential polynomial cell.box cell.box.anchor) (cell.cornerPrefix_point member corner))

/-- Two cleared boxes give equal potential differences at their same two contained points.

One original route built in the first box also lies in the second rectangle.
Its actual clear path is used twice in the proof, with no root selection or
second route execution.
-/
theorem overlap_potential_difference (first second : Cell polynomial ambient)
    (firstClearance : RegionClearance polynomial first.box)
    (secondClearance : RegionClearance polynomial second.box)
    (degreePositive : 0 < polynomial.natDegree) (start finish : Canonical)
    (firstStart : first.box.Contains start) (firstFinish : first.box.Contains finish)
    (secondStart : second.box.Contains start) (secondFinish : second.box.Contains finish) :
    windingPotential polynomial first.box finish - windingPotential polynomial first.box start =
      windingPotential polynomial second.box finish - windingPotential polynomial second.box start := by
  let route := ClearBoxPaths.Route.build firstClearance start finish firstStart firstFinish
  have left := ClearBoxPathWinding.Route.winding firstClearance degreePositive route firstStart
  have right := ClearBoxPathWinding.ClearPath.rawWinding_eq_potential secondClearance degreePositive
    route.path (ClearPath.InBox.mono (Box.Hull.refines (left := Box.Point.pointBox start)
      (right := Box.Point.pointBox finish) (outer := second.box) secondStart secondFinish)
      (ClearBoxPaths.Route.build_inBox firstClearance start finish firstStart firstFinish))
  exact left.symm.trans right

namespace Contacts

variable {first second : Cell polynomial ambient} {point : Canonical}

/-- The actual shared-corner connector has the exact relative-potential discrepancy at the contact point.

Both original cell clearances and actual endpoint incidences are retained.
Every selected prefix and its reverse is the original anchorWalk cache;
this equality does not identify sheets or root Owners.
-/
theorem anchorWalk_winding (contact : Contacts first second point)
    (firstMember : first ∈ grid.cells) (secondMember : second ∈ grid.cells)
    (firstClearance : RegionClearance polynomial first.box)
    (secondClearance : RegionClearance polynomial second.box)
    (degreePositive : 0 < polynomial.natDegree)
    (firstInside : first.box.Contains point) (secondInside : second.box.Contains point) :
    PreparedPathWinding.ClearPath.rawWinding (contact.anchorWalk firstMember secondMember).path =
      (windingPotential polynomial first.box point - windingPotential polynomial first.box first.box.anchor) -
        (windingPotential polynomial second.box point - windingPotential polynomial second.box second.box.anchor) := by
  let corners := contact.commonCorner
  let front := first.cornerPrefix firstMember corners.val.1
  let back := second.cornerPrefix secondMember corners.val.2
  have common : front.1 = back.1 :=
    (first.cornerPrefix_point firstMember corners.val.1).trans
      (corners.property.trans (second.cornerPrefix_point secondMember corners.val.2).symm)
  have overlap := overlap_potential_difference first second firstClearance secondClearance degreePositive
    point (first.cornerPoint corners.val.1) firstInside (first.cornerPoint_inside corners.val.1)
    secondInside (Eq.mpr (congrArg second.box.Contains corners.property)
      (second.cornerPoint_inside corners.val.2))
  change PreparedPathWinding.ClearPath.rawWinding
    (front.2.append (back.2.castEndpoints rfl common.symm).reverse).path = _
  rewrite [Winding.Walk.append_winding, Winding.Walk.reverse_winding,
    Winding.Walk.castEndpoints_winding,
    first.cornerPrefix_winding firstMember firstClearance degreePositive,
    second.cornerPrefix_winding secondMember secondClearance degreePositive]
  rewrite [corners.property] at overlap
  rewrite [corners.property]
  omega0

end Contacts

end Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell
