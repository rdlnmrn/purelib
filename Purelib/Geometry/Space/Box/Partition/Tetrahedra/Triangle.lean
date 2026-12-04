module

public import Purelib.Geometry.Space.Box.Tetrahedra.Planes
public import Purelib.Geometry.Space.Box.Partition.Common
public import Purelib.Geometry.Space.Box.Partition.Segment.Fan
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring

/-! # Locate all of a conforming triangle in an original box tetrahedron

A rational triangle whose corners remain on one closed side of every
original facet plane lies in the tetrahedron selected at its barycenter.
A zero plane reading at the barycenter permits ties only when all three
corner readings of that plane are zero.
-/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {box other : Box}

/-- The spatial affine combination of the three original corners of the triangle. -/
@[expose] public def trianglePoint (corners : Fin 3 → Fin 3 → Rational)
    (weights : Fin 3 → Rational) (axis : Fin 3) : Rational :=
  sumFin (fun corner => weights corner * corners corner axis)

/-- The common positive weight for the three original corners at their barycenter. -/
private def centerWeight (_ : Fin 3) : Rational := 1 / 3

/-- Every barycenter weight is strictly positive. -/
private theorem centerWeight_pos (corner : Fin 3) : 0 < centerWeight corner := by
  change (0 : Rational) < 1 / 3
  decide +kernel

/-- The three original barycenter weights sum to one. -/
private theorem centerWeight_total : sumFin centerWeight = 1 := by
  change sumFin (fun _ : Fin 3 => (1 : Rational) / 3) = 1
  decide +kernel

/-- The barycenter of the three original corners uses equal rational weights. -/
public def triangleBarycenter (corners : Fin 3 → Fin 3 → Rational) : Fin 3 → Rational :=
  trianglePoint corners centerWeight

/-- The retained barycenter reads the exact affine weights one third on each corner. -/
public theorem triangleBarycenter_eq (corners : Fin 3 → Fin 3 → Rational) :
    triangleBarycenter corners = trianglePoint corners (fun _ => 1 / 3) := (rfl)

/-- Every original box containing the corners also contains their barycenter. -/
private theorem barycenter_inside (leaf : Box) (corners : Fin 3 → Fin 3 → Rational)
    (inside : ∀ corner, leaf.Contains (corners corner)) : leaf.Contains (triangleBarycenter corners) := by
  intro axis
  have lower := sumFin_le (fun corner => Arithmetic.mul_le_mul_of_nonneg_left_direct
    ((inside corner axis).1) (centerWeight_pos corner).le)
  have upper := sumFin_le (fun corner => Arithmetic.mul_le_mul_of_nonneg_left_direct
    ((inside corner axis).2) (centerWeight_pos corner).le)
  rw [sumFin_mul_right, centerWeight_total, one_mul] at lower
  rw [sumFin_mul_right, centerWeight_total, one_mul] at upper
  exact ⟨lower, upper⟩

/-- All three corners stay on one closed side of the displayed original facet plane. -/
public abbrev TriangleFacetConforms (leaf : Box) (index : Fin 6) (slot : Fin 4)
    (corners : Fin 3 → Fin 3 → Rational) : Prop :=
  let plane := leaf.tetrahedronWeightPlane index slot
  let level := fun corner => plane.normal.dot ⟨corners corner 0, corners corner 1, corners corner 2⟩ + plane.constant
  (∀ corner, 0 ≤ level corner) ∨ (∀ corner, level corner ≤ 0)

/-- The triangle conforms to every original tetrahedron facet plane. -/
public abbrev TriangleConforms (leaf : Box) (corners : Fin 3 → Fin 3 → Rational) : Prop :=
  ∀ index slot, TriangleFacetConforms leaf index slot corners

/-- Check all twenty-four original facet occurrences, returning the first plane that splits the corners. -/
public def checkTriangleFacets (leaf : Box) (corners : Fin 3 → Fin 3 → Rational) :
    Check (fun face : Fin (6 * 4) => TriangleFacetConforms leaf (divNat face) (modNat face) corners) :=
  Check.check (fun face : Fin (6 * 4) => TriangleFacetConforms leaf (divNat face) (modNat face) corners)

/-- Exhaustive checked facet tests certify the triangle's one-side condition in the original box. -/
public theorem TriangleConforms.ofFacets {leaf : Box} {corners : Fin 3 → Fin 3 → Rational}
    (tested : ∀ face : Fin (6 * 4), TriangleFacetConforms leaf (divNat face) (modNat face) corners) :
    TriangleConforms leaf corners := by
  intro index slot
  have selected := tested (Fin.mkDivMod index slot)
  rw [divNat_mkDivMod, modNat_mkDivMod] at selected
  exact selected

/-- Convex refinement preserves the closed side of a previously processed original facet.

Each new corner is an affine combination of the three displayed parent
corners with nonnegative coefficients. The same weak inequality survives
even when a new corner lies exactly on the original plane.
-/
public theorem TriangleFacetConforms.refines {leaf : Box} {index : Fin 6} {slot : Fin 4}
    {corners : Fin 3 → Fin 3 → Rational} (previous : TriangleFacetConforms leaf index slot corners)
    (weights : Fin 3 → Fin 3 → Rational) (nonnegative : ∀ row column, 0 ≤ weights row column)
    (total : ∀ row, sumFin (weights row) = 1) :
    TriangleFacetConforms leaf index slot (fun row => trianglePoint corners (weights row)) := by
  let plane := leaf.tetrahedronWeightPlane index slot
  let level := fun (point : Fin 3 → Rational) => plane.normal.dot ⟨point 0, point 1, point 2⟩ + plane.constant
  have reading (row : Fin 3) : level (trianglePoint corners (weights row)) =
      sumFin (fun column => weights row column * level (corners column)) := by
    calc
      _ = leaf.tetrahedronWeights index (trianglePoint corners (weights row)) slot :=
        leaf.tetrahedronWeightPlane_read index slot _
      _ = sumFin (fun column => weights row column * leaf.tetrahedronWeights index (corners column) slot) :=
        leaf.tetrahedronWeights_affine index slot corners (weights row) (total row)
      _ = _ := sumFin_congr (fun column => congrArg (fun value => weights row column * value)
        (leaf.tetrahedronWeightPlane_read index slot (corners column)).symm)
  rcases previous with above | below
  · refine Or.inl (fun row => ?_)
    change 0 ≤ level (trianglePoint corners (weights row))
    rw [reading]
    exact weight_sum_nonnegative _ (fun column => Arithmetic.mul_nonneg_direct (nonnegative row column) (above column))
  · refine Or.inr (fun row => ?_)
    change level (trianglePoint corners (weights row)) ≤ 0
    rw [reading]
    have paid := sumFin_le (left := fun column => weights row column * level (corners column))
      (right := fun _ => (0 : Rational)) (fun column => by
        have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct (below column) (nonnegative row column)
        rw [mul_zero] at scaled
        exact scaled)
    rw [sumFin_zero] at paid
    exact paid

/-- Nonpositive corner readings and a nonnegative barycenter reading force all corners onto the plane. -/
private theorem corner_nonnegative_of_center {levels : Fin 3 → Rational}
    (nonpositive : ∀ corner, levels corner ≤ 0)
    (mean : 0 ≤ sumFin (fun corner => centerWeight corner * levels corner)) (corner : Fin 3) :
    0 ≤ levels corner := by
  have bounded := sumFin_le (right := fun other =>
    if other = corner then centerWeight other * levels other else 0) (fun other => by
      by_cases same : other = corner
      · rw [ite_eq_left same]
      · rw [ite_eq_right same]
        have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct (nonpositive other) (centerWeight_pos other).le
        rw [mul_zero] at scaled
        exact scaled)
  rw [sumFin_ite_eq] at bounded
  have selected := mean.trans bounded
  rw [mul_comm] at selected
  rw [← zero_mul (centerWeight corner)] at selected
  exact Arithmetic.le_of_mul_le_mul_right_direct selected (centerWeight_pos corner)

/-- A triangle on one side of an axis plane lies above it when its barycenter does.

When the barycenter is on the plane, its three positive weights rule
out any strict departure to the opposite side.
-/
public theorem triangleCorners_above_of_side {corners : Fin 3 → Fin 3 → Rational} {bound : Rational}
    (axis : Fin 3) (center : bound ≤ triangleBarycenter corners axis)
    (side : (∀ corner, bound ≤ corners corner axis) ∨ (∀ corner, corners corner axis ≤ bound))
    (corner : Fin 3) : bound ≤ corners corner axis := by
  rcases side with contained | outside
  · exact contained corner
  · let levels := fun row => corners row axis - bound
    have mean : sumFin (fun row => centerWeight row * levels row) = triangleBarycenter corners axis - bound := by
      calc
        _ = sumFin (fun row => centerWeight row * corners row axis - centerWeight row * bound) :=
          sumFin_congr (fun row => by unfold levels; ring1)
        _ = _ := by
          rw [sumFin_sub, sumFin_mul_right, centerWeight_total, one_mul]
          rfl
    have nonnegative := (Arithmetic.sub_nonneg_direct center).trans_eq mean.symm
    have nonpositive (row : Fin 3) : levels row ≤ 0 :=
      (Arithmetic.sub_le_sub_right_direct (outside row) bound).trans_eq (sub_self bound)
    exact Arithmetic.le_of_sub_nonneg_direct
      (corner_nonnegative_of_center nonpositive nonnegative corner)

/-- A triangle on one side of an axis plane lies below it when its barycenter does.

When the barycenter is on the plane, its three positive weights rule
out any strict departure to the opposite side.
-/
public theorem triangleCorners_below_of_side {corners : Fin 3 → Fin 3 → Rational} {bound : Rational}
    (axis : Fin 3) (center : triangleBarycenter corners axis ≤ bound)
    (side : (∀ corner, corners corner axis ≤ bound) ∨ (∀ corner, bound ≤ corners corner axis))
    (corner : Fin 3) : corners corner axis ≤ bound := by
  rcases side with contained | outside
  · exact contained corner
  · let levels := fun row => bound - corners row axis
    have mean : sumFin (fun row => centerWeight row * levels row) = bound - triangleBarycenter corners axis := by
      calc
        _ = sumFin (fun row => centerWeight row * bound - centerWeight row * corners row axis) :=
          sumFin_congr (fun row => by unfold levels; ring1)
        _ = _ := by
          rw [sumFin_sub, sumFin_mul_right, centerWeight_total, one_mul]
          rfl
    have nonnegative := (Arithmetic.sub_nonneg_direct center).trans_eq mean.symm
    have nonpositive (row : Fin 3) : levels row ≤ 0 :=
      (Arithmetic.sub_le_sub_right_direct (outside row) (corners row axis)).trans_eq (sub_self (corners row axis))
    exact Arithmetic.le_of_sub_nonneg_direct
      (corner_nonnegative_of_center nonpositive nonnegative corner)

/-- The containing box of a barycenter contains the whole triangle when every boundary side is respected.

On either boundary plane, all original corners lie on a single closed
side. If the barycenter lies exactly on that plane, positive barycenter
weights rule out any strict crossing into the exterior.
-/
public theorem triangleCornersInside_of_boundarySides {leaf : Box} {corners : Fin 3 → Fin 3 → Rational}
    (center : leaf.Contains (triangleBarycenter corners))
    (lower : ∀ axis, (∀ corner, (leaf.axis axis).lower ≤ corners corner axis) ∨
      (∀ corner, corners corner axis ≤ (leaf.axis axis).lower))
    (upper : ∀ axis, (∀ corner, corners corner axis ≤ (leaf.axis axis).upper) ∨
      (∀ corner, (leaf.axis axis).upper ≤ corners corner axis)) :
    ∀ corner, leaf.Contains (corners corner) :=
  fun corner axis => ⟨triangleCorners_above_of_side axis (center axis).1 (lower axis) corner,
    triangleCorners_below_of_side axis (center axis).2 (upper axis) corner⟩

/-- The barycenter selects one original tetrahedron and all corners fit that same packed occurrence. -/
public abbrev TriangleLocation (partition : Partition box) (leaf : Fin partition.leaves.length)
    (corners : Fin 3 → Fin 3 → Rational) :=
  { center : (partition.leaves.get leaf).TetrahedronLocation (triangleBarycenter corners) //
    ∀ corner, SegmentPiece.FanCornerFits partition (Fin.mkDivMod leaf center.index) corners corner }

/-- Locate the exact barycenter, retaining the three original corner guarantees for its chosen tetrahedron.

The side tests are weak in both directions. If the barycenter is on a
shared face, the same original locator tie rule still gives a cell that
contains the entire triangle.
-/
public def locateTriangle (partition : Partition box) (proper : box.Proper)
    (leaf : Fin partition.leaves.length) (corners : Fin 3 → Fin 3 → Rational)
    (inside : ∀ corner, (partition.leaves.get leaf).Contains (corners corner))
    (conforming : TriangleConforms (partition.leaves.get leaf) corners) :
    TriangleLocation partition leaf corners := by
  let child := partition.leaves.get leaf
  let childProper := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
  let center := child.locateTetrahedron childProper (triangleBarycenter corners)
    (barycenter_inside child corners inside)
  refine ⟨center, fun corner slot => ?_⟩
  let cell := Fin.mkDivMod leaf center.index
  change 0 ≤ (partition.leaves.get (divNat cell)).tetrahedronWeights (modNat cell) (corners corner) slot
  unfold cell
  rw [divNat_mkDivMod, modNat_mkDivMod]
  rcases conforming center.index slot with positive | negative
  · exact (positive corner).trans_eq (child.tetrahedronWeightPlane_read center.index slot (corners corner))
  · have centerFits : 0 ≤ child.tetrahedronWeights center.index (triangleBarycenter corners) slot :=
      (child.tetrahedronWeights_of_location childProper center slot).symm ▸ center.barycentric.nonnegative slot
    have weights := child.tetrahedronWeights_affine center.index slot corners centerWeight centerWeight_total
    exact corner_nonnegative_of_center
      (fun corner => (child.tetrahedronWeightPlane_read center.index slot (corners corner)).symm ▸ negative corner)
      (weights ▸ centerFits) corner

namespace TriangleLocation

variable {partition : Partition box} {leaf : Fin partition.leaves.length} {corners : Fin 3 → Fin 3 → Rational}

/-- Build the triangle location in a specified original tetrahedron from its three checked corner locations.

The barycenter is constructed in that same tetrahedron. Its four
nonnegative weights follow by convex interpolation of the actual
corner weights, preserving the supplied occurrence even on ties.
-/
public def ofCorners (proper : box.Proper) (index : Fin 6)
    (original : ∀ corner, {located : (partition.leaves.get leaf).TetrahedronLocation (corners corner) //
      located.index = index}) : TriangleLocation partition leaf corners := by
  let child := partition.leaves.get leaf
  let childProper := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
  have fits (corner : Fin 3) (slot : Fin 4) : 0 ≤ child.tetrahedronWeights index (corners corner) slot := by
    let saved := original corner
    rw [← saved.property, child.tetrahedronWeights_of_location childProper saved.val slot]
    exact saved.val.barycentric.nonnegative slot
  let center := child.locateTetrahedronAt childProper index (triangleBarycenter corners) (fun slot => by
    change 0 ≤ child.tetrahedronWeights index (fun axis => sumFin (fun i => centerWeight i * corners i axis)) slot
    rw [child.tetrahedronWeights_affine _ _ corners centerWeight centerWeight_total]
    exact weight_sum_nonnegative _ (fun corner =>
      Arithmetic.mul_nonneg_direct (centerWeight_pos corner).le (fits corner slot)))
  refine ⟨center.val, fun corner slot => ?_⟩
  change 0 ≤ (partition.leaves.get (divNat (Fin.mkDivMod leaf center.val.index))).tetrahedronWeights
    (modNat (Fin.mkDivMod leaf center.val.index)) (corners corner) slot
  rw [divNat_mkDivMod, modNat_mkDivMod, center.property]
  exact fits corner slot

/-- The corner-based construction retains the supplied original tetrahedron. -/
public theorem ofCorners_index (proper : box.Proper) (index : Fin 6)
    (original : ∀ corner, {located : (partition.leaves.get leaf).TetrahedronLocation (corners corner) //
      located.index = index}) : (ofCorners proper index original).val.index = index := by
  unfold ofCorners
  exact ((partition.leaves.get leaf).locateTetrahedronAt _ index (triangleBarycenter corners) _).property

/-- Read each original triangle corner in exactly the stored tetrahedron. -/
public def atCorner (saved : TriangleLocation partition leaf corners) (proper : box.Proper) (corner : Fin 3) :
    {located : (partition.leaves.get leaf).TetrahedronLocation (corners corner) //
      located.index = saved.val.index} :=
  let child := partition.leaves.get leaf
  child.locateTetrahedronAt (partition.leaf_proper proper (List.getElem_mem leaf.isLt)) saved.val.index
    (corners corner) (fun slot => by
      have fits := saved.property corner slot
      change 0 ≤ (partition.leaves.get (divNat (Fin.mkDivMod leaf saved.val.index))).tetrahedronWeights
        (modNat (Fin.mkDivMod leaf saved.val.index)) (corners corner) slot at fits
      rw [divNat_mkDivMod, modNat_mkDivMod] at fits
      exact fits)

/-- The selected packed occurrence consists of the original enclosing leaf and the barycenter's tetrahedron. -/
@[expose] public def cell (saved : TriangleLocation partition leaf corners) : Index partition :=
  Fin.mkDivMod leaf saved.val.index

/-- Read exact original barycentric coordinates for every point of the closed triangle. -/
public def atWeights (saved : TriangleLocation partition leaf corners) (proper : box.Proper)
    (weights : Fin 3 → Rational) (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1) :
    { found : (partition.leaves.get leaf).TetrahedronLocation (trianglePoint corners weights) //
      found.index = saved.val.index } := by
  let child := partition.leaves.get leaf
  refine child.locateTetrahedronAt (partition.leaf_proper proper (List.getElem_mem leaf.isLt)) saved.val.index
    (trianglePoint corners weights) (fun slot => ?_)
  change 0 ≤ child.tetrahedronWeights saved.val.index (fun axis => sumFin _) slot
  rw [child.tetrahedronWeights_affine _ _ corners weights total]
  apply weight_sum_nonnegative
  intro corner
  have fits := saved.property corner slot
  change 0 ≤ (partition.leaves.get (divNat saved.cell)).tetrahedronWeights
    (modNat saved.cell) (corners corner) slot at fits
  unfold cell at fits
  rw [divNat_mkDivMod, modNat_mkDivMod] at fits
  exact Arithmetic.mul_nonneg_direct (nonnegative corner) fits

/-- Each returned weight is the same convex combination of the original cell's three corner readings. -/
public theorem atWeights_weight (saved : TriangleLocation partition leaf corners) (proper : box.Proper)
    (weights : Fin 3 → Rational) (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1)
    (slot : Fin 4) : (saved.atWeights proper weights nonnegative total).val.barycentric.weight slot =
      sumFin (fun corner => weights corner *
        (partition.leaves.get leaf).tetrahedronWeights saved.val.index (corners corner) slot) := by
  let child := partition.leaves.get leaf
  let found := saved.atWeights proper weights nonnegative total
  have exactWeight := child.tetrahedronWeights_of_location
    (partition.leaf_proper proper (List.getElem_mem leaf.isLt)) found.val slot
  rw [found.property] at exactWeight
  exact exactWeight.symm.trans (child.tetrahedronWeights_affine _ _ corners weights total)

end TriangleLocation
end Purelib.Geometry.Space.Box.Partition.Tetrahedra

namespace Purelib.Geometry.Space.Box.Partition.CommonRefinement

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Tetrahedra (TriangleConforms TriangleFacetConforms TriangleLocation checkTriangleFacets triangleBarycenter)

variable {box other : Box} {first : box.Partition} {last : other.Partition}

/-- Read the same conforming triangle in the original tetrahedron of each retained parent leaf.

The corners belong to the specified common leaf. Its stored parent
references supply each original occurrence and the inclusion witnesses.
The two original barycenter locators select their own tetrahedra.
-/
public def locateTriangle (shared : CommonRefinement first last) (firstProper : box.Proper)
    (lastProper : other.Proper) (leaf : Fin shared.partition.leaves.length)
    (corners : Fin 3 → Fin 3 → Rational)
    (inside : ∀ corner, (shared.partition.leaves.get leaf).Contains (corners corner))
    (firstSide : TriangleConforms (first.leaves.get (shared.firstParents leaf).val) corners)
    (lastSide : TriangleConforms (last.leaves.get (shared.lastParents leaf).val) corners) :
    TriangleLocation first (shared.firstParents leaf).val corners ×
      TriangleLocation last (shared.lastParents leaf).val corners :=
  let left := shared.firstParents leaf
  let right := shared.lastParents leaf
  ⟨Tetrahedra.locateTriangle first firstProper left.val corners
      (fun corner => left.property.contains (inside corner)) firstSide,
    Tetrahedra.locateTriangle last lastProper right.val corners
      (fun corner => right.property.contains (inside corner)) lastSide⟩

set_option genInjectivity false in
/-- The actual common leaf and original tetrahedra either contain the whole triangle or retain a failed test.

The common partition selects the leaf at the triangle's barycenter.
A failed test identifies an original corner and coordinate, or an
original tetrahedron and facet in one of the two parent partitions.
-/
public inductive TriangleInspection (shared : CommonRefinement first last)
    (leaf : Fin shared.partition.leaves.length) (corners : Fin 3 → Fin 3 → Rational) where
  /-- A corner lies outside one axis of the actual common leaf. -/
  | outside (corner axis : Fin 3)
      (failed : ¬ ((shared.partition.leaves.get leaf).axis axis).Contains (corners corner axis))
  /-- An exact facet of the first original parent separates the triangle's corners. -/
  | firstFacet (tetrahedron : Fin 6) (facet : Fin 4) (failed : ¬ TriangleFacetConforms
      (first.leaves.get (shared.firstParents leaf).val) tetrahedron facet corners)
  /-- An exact facet of the last original parent separates the triangle's corners. -/
  | lastFacet (tetrahedron : Fin 6) (facet : Fin 4) (failed : ¬ TriangleFacetConforms
      (last.leaves.get (shared.lastParents leaf).val) tetrahedron facet corners)
  /-- Both original tetrahedra contain every convex combination of the triangle's corners. -/
  | located (firstLocation : TriangleLocation first (shared.firstParents leaf).val corners)
      (lastLocation : TriangleLocation last (shared.lastParents leaf).val corners)

/-- Locate a triangle in two original box partitions without a submitted common leaf index.

Locate the exact barycenter in the retained common partition and keep
that bounded index. Check all original corner coordinates and both sets
of original parent facets before recovering the two triangle locations.
-/
public def inspectTriangle (shared : CommonRefinement first last) (firstProper : box.Proper)
    (lastProper : other.Proper) (corners : Fin 3 → Fin 3 → Rational)
    (inside : ∀ corner, box.Contains (corners corner)) :
    (leaf : { index : Fin shared.partition.leaves.length //
      (shared.partition.leaves.get index).Contains (triangleBarycenter corners) }) ×
      TriangleInspection shared leaf.val corners := by
  let selected := shared.partition.locate (triangleBarycenter corners) (Tetrahedra.barycenter_inside box corners inside)
  let leaf := shared.partition.leaves.get selected.val
  let fits := fun index : Fin (3 * 3) => (leaf.axis (modNat index)).Contains (corners (divNat index) (modNat index))
  refine ⟨selected, ?_⟩
  match Check.check fits with
  | .invalid index failed => exact .outside (divNat index) (modNat index) failed
  | .valid contained =>
    have allCorners (corner axis : Fin 3) : (leaf.axis axis).Contains (corners corner axis) := by
      have tested := contained (Fin.mkDivMod corner axis)
      change (leaf.axis (modNat (Fin.mkDivMod corner axis))).Contains
        (corners (divNat (Fin.mkDivMod corner axis)) (modNat (Fin.mkDivMod corner axis))) at tested
      rw [modNat_mkDivMod, divNat_mkDivMod] at tested
      exact tested
    let firstBox := first.leaves.get (shared.firstParents selected.val).val
    let lastBox := last.leaves.get (shared.lastParents selected.val).val
    match checkTriangleFacets firstBox corners with
    | .invalid index failed => exact .firstFacet (divNat index) (modNat index) failed
    | .valid firstSide =>
      match checkTriangleFacets lastBox corners with
      | .invalid index failed => exact .lastFacet (divNat index) (modNat index) failed
      | .valid lastSide =>
        let located := shared.locateTriangle firstProper lastProper selected.val corners allCorners
          (TriangleConforms.ofFacets firstSide) (TriangleConforms.ofFacets lastSide)
        exact .located located.1 located.2

/-- The original box and tetrahedron side certificates force the retained inspection to locate the triangle. -/
public theorem TriangleInspection.exists_location {shared : CommonRefinement first last}
    {leaf : Fin shared.partition.leaves.length} {corners : Fin 3 → Fin 3 → Rational}
    (observed : TriangleInspection shared leaf corners)
    (center : (shared.partition.leaves.get leaf).Contains (triangleBarycenter corners))
    (lower : ∀ axis, (∀ corner, ((shared.partition.leaves.get leaf).axis axis).lower ≤ corners corner axis) ∨
      (∀ corner, corners corner axis ≤ ((shared.partition.leaves.get leaf).axis axis).lower))
    (upper : ∀ axis, (∀ corner, corners corner axis ≤ ((shared.partition.leaves.get leaf).axis axis).upper) ∨
      (∀ corner, ((shared.partition.leaves.get leaf).axis axis).upper ≤ corners corner axis))
    (firstSide : TriangleConforms (first.leaves.get (shared.firstParents leaf).val) corners)
    (lastSide : TriangleConforms (last.leaves.get (shared.lastParents leaf).val) corners) :
    ∃ firstLocation lastLocation, observed = .located firstLocation lastLocation := by
  cases observed with
  | outside corner axis failed =>
    exact (failed (Tetrahedra.triangleCornersInside_of_boundarySides center lower upper corner axis)).elim
  | firstFacet tetrahedron facet failed => exact (failed (firstSide tetrahedron facet)).elim
  | lastFacet tetrahedron facet failed => exact (failed (lastSide tetrahedron facet)).elim
  | located firstLocation lastLocation => exact ⟨firstLocation, lastLocation, rfl⟩

end Purelib.Geometry.Space.Box.Partition.CommonRefinement
