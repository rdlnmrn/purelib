module

public import Purelib.Geometry.Space.Box.Partition.Transport
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Ambient
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Perturbation
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.List.Minimum
import Purelib.Tactic.Ring

/-! # Actual box partitions with zero-avoiding transported grid coordinates -/

namespace Purelib.Geometry.Surfaces.Implicit.GridPerturbation

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data.Rat.Bounds.Abs (abs_pos_direct)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Space.Box.Partition (EndpointMap Transported)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (vertices vertices_mkDivMod)
open Purelib.Polynomial.Multivariate
open Sparse

variable {equation : Sparse Rational 3} {box : Box}

/-- A retained knot belongs to its original axis and stays below the upper wall when translated. -/
private abbrev Knot (box : Box) (mapping : Fin 3 → Rational → Rational) (axis : Fin 3) (value : Rational) :=
  (box.axis axis).Contains value ∧
    (¬ fixed box (fun _ => value) axis → mapping axis value < (box.axis axis).upper)

/-- At a fixed endpoint the selected axis map reads the original coordinate. -/
private theorem coordinate_fixed (equation : Sparse Rational 3) (box : Box) (parameter : Rational)
    (axis : Fin 3) (value : Rational) (stationary : fixed box (fun _ => value) axis) :
    coordinate box equation parameter axis value = value :=
  (point_coordinate box equation parameter (fun _ => value) axis).symm.trans
    (point_fixed box equation parameter (fun _ => value) stationary)

/-- The common interior translation acts by the exact same scalar addition. -/
private theorem coordinate_moved (equation : Sparse Rational 3) (box : Box) (parameter : Rational)
    (axis : Fin 3) (value : Rational) (movable : ¬ fixed box (fun _ => value) axis) :
    coordinate box equation parameter axis value = value + Kronecker.displacement equation parameter axis :=
  (point_coordinate box equation parameter (fun _ => value) axis).symm.trans
    (point_moved box equation parameter (fun _ => value) movable)

/-- The common positive translation preserves strict order of original knots with available room. -/
private theorem coordinate_order {parameter : Rational} (positive : 0 < parameter)
    (axis : Fin 3) (first last : Rational)
    (left : Knot box (coordinate box equation parameter) axis first)
    (_right : Knot box (coordinate box equation parameter) axis last)
    (ordered : first < last) :
    coordinate box equation parameter axis first < coordinate box equation parameter axis last := by
  by_cases stationary : fixed box (fun _ => first) axis
  · rw [coordinate_fixed equation box parameter axis first stationary]
    by_cases endpoint : fixed box (fun _ => last) axis
    · rw [coordinate_fixed equation box parameter axis last endpoint]
      exact ordered
    · rw [coordinate_moved equation box parameter axis last endpoint]
      have grows := Arithmetic.add_lt_add_left_direct (Kronecker.displacement_pos equation axis positive) last
      rw [add_zero] at grows
      exact ordered.trans grows
  · by_cases endpoint : fixed box (fun _ => last) axis
    · rw [coordinate_fixed equation box parameter axis last endpoint]
      cases endpoint with
      | inl lower =>
        rw [box.endpoint_lower] at lower
        change last = (box.axis axis).lower at lower
        exact (ordered.2 (lower.symm ▸ left.1.1)).elim
      | inr upper =>
        rw [box.endpoint_upper] at upper
        change last = (box.axis axis).upper at upper
        rw [upper]
        exact left.2 stationary
    · rw [coordinate_moved equation box parameter axis first stationary,
        coordinate_moved equation box parameter axis last endpoint]
      exact Arithmetic.add_lt_add_right_direct ordered _

/-- The selected map separates distinct original retained knot values. -/
private theorem coordinate_injective {parameter : Rational} (positive : 0 < parameter)
    (axis : Fin 3) {first last : Rational}
    (left : Knot box (coordinate box equation parameter) axis first)
    (right : Knot box (coordinate box equation parameter) axis last)
    (same : coordinate box equation parameter axis first = coordinate box equation parameter axis last) :
    first = last := by
  by_cases original : first = last
  · exact original
  · cases Basic.le_total first last with
    | inl forward =>
      have strict : first < last := ⟨forward, fun reverse => original (Basic.le_antisymm _ _ forward reverse)⟩
      have moved := coordinate_order positive axis first last left right strict
      rw [same] at moved
      exact (moved.2 moved.1).elim
    | inr reverse =>
      have strict : last < first := ⟨reverse, fun forward => original (Basic.le_antisymm _ _ forward reverse)⟩
      have moved := coordinate_order positive axis last first right left strict
      rw [same] at moved
      exact (moved.2 moved.1).elim

/-- The common positive translation keeps weak order between two original knots whose images stay in the box. -/
private theorem coordinate_le {parameter : Rational} (positive : 0 < parameter) (axis : Fin 3)
    {first last : Rational} (contained : (box.axis axis).Contains first)
    (upper : coordinate box equation parameter axis first ≤ (box.axis axis).upper)
    (ordered : first ≤ last) :
    coordinate box equation parameter axis first ≤ coordinate box equation parameter axis last := by
  by_cases firstFixed : fixed box (fun _ => first) axis
  · rw [coordinate_fixed equation box parameter axis first firstFixed]
    by_cases lastFixed : fixed box (fun _ => last) axis
    · rw [coordinate_fixed equation box parameter axis last lastFixed]
      exact ordered
    · rw [coordinate_moved equation box parameter axis last lastFixed]
      have grows := Arithmetic.add_lt_add_left_direct (Kronecker.displacement_pos equation axis positive) last
      rw [add_zero] at grows
      exact ordered.trans grows.le
  · by_cases lastFixed : fixed box (fun _ => last) axis
    · rw [coordinate_fixed equation box parameter axis last lastFixed]
      rcases lastFixed with lower | top
      · rw [box.endpoint_lower] at lower
        have firstAtLower := Basic.le_antisymm first (box.axis axis).lower (ordered.trans_eq lower) contained.1
        exact (firstFixed (Or.inl (firstAtLower.trans (box.endpoint_lower axis).symm))).elim
      · rw [box.endpoint_upper] at top
        exact upper.trans_eq top.symm
    · rw [coordinate_moved equation box parameter axis first firstFixed,
        coordinate_moved equation box parameter axis last lastFixed]
      exact Arithmetic.add_le_add_direct ordered le_rfl

/-- Outer axis endpoints have zero displacement. -/
private theorem outer_endpoints (equation : Sparse Rational 3) (box : Box) (parameter : Rational) :
    EndpointMap (coordinate box equation parameter) box box := by
  intro axis upper
  cases upper
  · exact (coordinate_fixed equation box parameter axis _ (Or.inl rfl)).symm
  · exact (coordinate_fixed equation box parameter axis _ (Or.inr rfl)).symm

/-- Spatial coordinates read exactly the original staircase vertex coordinates. -/
private theorem vertex_coordinate (cell : Box) (index : Fin 6) (slot : Fin 4) (axis : Fin 3) :
    spatialCoordinate (cell.tetrahedronVertices index slot) axis = cell.tetrahedronCoordinate index axis slot := by
  rw [cell.tetrahedronVertices_eq]
  exact spatialCoordinate_assembled (fun direction => cell.tetrahedronCoordinate index direction slot) axis

/-- The actual original corner inherited from a selected stored leaf belongs to the enclosing box. -/
private theorem vertex_contained (source : box.Partition) (leaf : Fin source.leaves.length)
    (index : Fin 6) (slot : Fin 4) :
    box.Contains (spatialCoordinate ((source.leaves.get leaf).tetrahedronVertices index slot)) := by
  let cell := source.leaves.get leaf
  have inside : cell.Contains (spatialCoordinate (cell.tetrahedronVertices index slot)) := by
    intro axis
    rw [vertex_coordinate]
    exact cell.tetrahedronCoordinate_contains index axis slot
  exact (source.leaf_refines (List.get_mem source.leaves leaf)).contains inside

set_option genInjectivity false in
/-- Parameter, corner-alignment and clearance laws for `Perturbed`. -/
public structure PerturbedLaws (source : box.Partition) (equation : Sparse Rational 3) (tolerance : Rational)
    (original : AmbientVertices source) (parameter : Rational)
    (moved : Transported (coordinate box equation parameter) source box)
    (ambient : AmbientVertices moved.partition) (samples : ambient.Samples equation)
    (vertexMargin : Rational) : Prop where
  /-- The chosen parameter is positive. -/
  positive : 0 < parameter
  /-- The chosen parameter is below the original tolerance. -/
  small : parameter < tolerance
  /-- The target carries exactly the original number of distinct vertex positions. -/
  ambientCount : ambient.proposal.count = original.proposal.count
  /-- The ambient index of each original local vertex is retained at the aligned target vertex. -/
  corner_eq : ∀ (leaf : Fin source.leaves.length) (index : Fin 6) (slot : Fin 4),
    (ambient.proposal.corner (Fin.mkDivMod (moved.leaf leaf) index) slot).val =
      (original.proposal.corner (Fin.mkDivMod leaf index) slot).val
  /-- The positive clearance comes from the selected nonzero grid coordinates. -/
  margin_pos : 0 < vertexMargin
  /-- The retained clearance is paid by every sampled original equation value. -/
  margin_le : ∀ index, vertexMargin ≤ Purelib.Data.Rat.Fraction.abs (samples.values.get index)

set_option genInjectivity false in
/-- The original corner bank and one actual transported partition with nonzero original equation readings. -/
public structure Perturbed (source : box.Partition) (equation : Sparse Rational 3) (tolerance : Rational) where
  /-- The deduplicated original ambient corner bank in its original index order. -/
  original : AmbientVertices source
  /-- A single chosen parameter for every moved knot. -/
  parameter : Rational
  /-- The actual new partition has the same leaf order and mapped original endpoints. -/
  moved : Transported (coordinate box equation parameter) source box
  /-- The actual target ambient indices reuse the original corner indices. -/
  ambient : AmbientVertices moved.partition
  /-- The original equation's actual cached values at the moved ambient vertices. -/
  samples : ambient.Samples equation
  /-- A single observed positive clearance for those actual sampled vertices. -/
  vertexMargin : Rational
  /-- Parameter, corner-alignment and clearance laws for the transported partition. -/
  laws : PerturbedLaws source equation tolerance original parameter moved ambient samples vertexMargin

namespace Perturbed

variable {source : box.Partition} {tolerance : Rational}

/-- The chosen parameter is positive. -/
public theorem positive (grid : Perturbed source equation tolerance) : 0 < grid.parameter :=
  grid.laws.positive

/-- The chosen parameter is below the original tolerance. -/
public theorem small (grid : Perturbed source equation tolerance) : grid.parameter < tolerance :=
  grid.laws.small

/-- The target carries exactly the original number of distinct vertex positions. -/
public theorem ambientCount (grid : Perturbed source equation tolerance) :
    grid.ambient.proposal.count = grid.original.proposal.count :=
  grid.laws.ambientCount

/-- The ambient index of each original local vertex is retained at the aligned target vertex. -/
public theorem corner_eq (grid : Perturbed source equation tolerance) :
    ∀ (leaf : Fin source.leaves.length) (index : Fin 6) (slot : Fin 4),
      (grid.ambient.proposal.corner (Fin.mkDivMod (grid.moved.leaf leaf) index) slot).val =
        (grid.original.proposal.corner (Fin.mkDivMod leaf index) slot).val :=
  grid.laws.corner_eq

/-- The positive clearance comes from the selected nonzero grid coordinates. -/
public theorem margin_pos (grid : Perturbed source equation tolerance) : 0 < grid.vertexMargin :=
  grid.laws.margin_pos

/-- The retained clearance is paid by every sampled original equation value. -/
public theorem margin_le (grid : Perturbed source equation tolerance) :
    ∀ index, grid.vertexMargin ≤ Purelib.Data.Rat.Fraction.abs (grid.samples.values.get index) :=
  grid.laws.margin_le

/-- The perturbation keeps the exact per-axis relation of a pair of original leaf intervals.

Both source positions are recovered from the actual moved bank. The common
coordinate movement preserves equality and weak separation along that axis.
-/
public theorem axisCompatible (grid : Perturbed source equation tolerance)
    (first last : Fin grid.moved.partition.leaves.length) (axis : Fin 3)
    (original : Box.Partition.AxisCompatible
      ((source.leaves.get (grid.moved.originalLeaf first)).axis axis)
      ((source.leaves.get (grid.moved.originalLeaf last)).axis axis)) :
    Box.Partition.AxisCompatible ((grid.moved.partition.leaves.get first).axis axis)
      ((grid.moved.partition.leaves.get last).axis axis) := by
  let oldFirst := grid.moved.originalLeaf first
  let oldLast := grid.moved.originalLeaf last
  have firstEnds := grid.moved.leaf_endpoints oldFirst
  have lastEnds := grid.moved.leaf_endpoints oldLast
  rw [grid.moved.leaf_originalLeaf first] at firstEnds
  rw [grid.moved.leaf_originalLeaf last] at lastEnds
  let cloud := coordinate box equation grid.parameter axis
  let before := (source.leaves.get oldFirst).axis axis
  let after := (source.leaves.get oldLast).axis axis
  let a := (grid.moved.partition.leaves.get first).axis axis
  let b := (grid.moved.partition.leaves.get last).axis axis
  have al := firstEnds axis false
  have au := firstEnds axis true
  have bl := lastEnds axis false
  have bu := lastEnds axis true
  rw [Box.endpoint_lower, Box.endpoint_lower] at al bl
  rw [Box.endpoint_upper, Box.endpoint_upper] at au bu
  change a.lower = cloud before.lower at al
  change a.upper = cloud before.upper at au
  change b.lower = cloud after.lower at bl
  change b.upper = cloud after.upper at bu
  rcases original with equal | ordered | ordered
  · exact Box.Partition.AxisCompatible.of_endpoints
      (al.trans ((congrArg (fun range : Interval.Bounds => cloud range.lower) equal).trans bl.symm))
      (au.trans ((congrArg (fun range : Interval.Bounds => cloud range.upper) equal).trans bu.symm))
  · have contained := source.leaf_refines (List.get_mem source.leaves oldFirst) axis
    have within : (box.axis axis).Contains before.upper := ⟨contained.1.trans before.valid, contained.2⟩
    have cap := (grid.moved.partition.leaf_refines (List.get_mem grid.moved.partition.leaves first) axis).2
    have moved := coordinate_le grid.positive axis within (au.symm.trans_le cap) ordered
    exact Or.inr (Or.inl ((au.trans_le moved).trans_eq bl.symm))
  · have contained := source.leaf_refines (List.get_mem source.leaves oldLast) axis
    have within : (box.axis axis).Contains after.upper := ⟨contained.1.trans after.valid, contained.2⟩
    have cap := (grid.moved.partition.leaf_refines (List.get_mem grid.moved.partition.leaves last) axis).2
    have moved := coordinate_le grid.positive axis within (bu.symm.trans_le cap) ordered
    exact Or.inr (Or.inr ((bu.trans_le moved).trans_eq al.symm))

/-- Every pair of leaves of an actually moved synchronous grid remains aligned in every coordinate. -/
public theorem bisect_axisCompatible {schedule : List (Fin 3)}
    (grid : Perturbed (Box.Partition.bisect schedule box) equation tolerance) (proper : box.Proper)
    (first last : Fin grid.moved.partition.leaves.length) (axis : Fin 3) :
    Box.Partition.AxisCompatible ((grid.moved.partition.leaves.get first).axis axis)
      ((grid.moved.partition.leaves.get last).axis axis) :=
  grid.axisCompatible first last axis (Box.Partition.bisect_axisCompatible schedule axis proper proper rfl
    (List.get_mem _ (grid.moved.originalLeaf first)) (List.get_mem _ (grid.moved.originalLeaf last)))

/-- Each transported leaf's width grows by at most the positive displacement of one original knot.

Both endpoints use the same coordinate map. The upper endpoint translates
by at most that displacement, and the lower endpoint cannot decrease.
-/
public theorem width_le_displacement (grid : Perturbed source equation tolerance)
    (leaf : Fin grid.moved.partition.leaves.length) (axis : Fin 3) :
    ((grid.moved.partition.leaves.get leaf).axis axis).width ≤
      ((source.leaves.get (grid.moved.originalLeaf leaf)).axis axis).width +
        Kronecker.displacement equation grid.parameter axis := by
  let original := source.leaves.get (grid.moved.originalLeaf leaf)
  let target := grid.moved.partition.leaves.get leaf
  let displacement := Kronecker.displacement equation grid.parameter axis
  have nonnegative : 0 ≤ displacement := (Kronecker.displacement_pos equation axis grid.positive).le
  have endpoints := grid.moved.leaf_endpoints (grid.moved.originalLeaf leaf)
  rw [grid.moved.leaf_originalLeaf leaf] at endpoints
  have lower := endpoints axis false
  have upper := endpoints axis true
  rw [target.endpoint_lower, original.endpoint_lower] at lower
  rw [target.endpoint_upper, original.endpoint_upper] at upper
  have low : (original.axis axis).lower ≤ (target.axis axis).lower := by
    rw [lower]
    by_cases stationary : fixed box (fun _ => (original.axis axis).lower) axis
    · rw [coordinate_fixed equation box grid.parameter axis _ stationary]
    · rw [coordinate_moved equation box grid.parameter axis _ stationary]
      exact le_add_of_nonneg_right nonnegative
  have high : (target.axis axis).upper ≤ (original.axis axis).upper + displacement := by
    rw [upper]
    by_cases stationary : fixed box (fun _ => (original.axis axis).upper) axis
    · rw [coordinate_fixed equation box grid.parameter axis _ stationary]
      exact le_add_of_nonneg_right nonnegative
    · rw [coordinate_moved equation box grid.parameter axis _ stationary]
  change (target.axis axis).upper - (target.axis axis).lower ≤
    (original.axis axis).upper - (original.axis axis).lower + displacement
  exact (Arithmetic.sub_le_sub_direct high low).trans_eq (by ring1)

/-- With a tolerance at most one, each actual transported width grows by less than that tolerance. -/
public theorem width_lt_add_tolerance (grid : Perturbed source equation tolerance) (unit : tolerance ≤ 1)
    (leaf : Fin grid.moved.partition.leaves.length) (axis : Fin 3) :
    ((grid.moved.partition.leaves.get leaf).axis axis).width <
      ((source.leaves.get (grid.moved.originalLeaf leaf)).axis axis).width + tolerance := by
  have shift := Kronecker.displacement_le equation axis grid.positive.le (grid.small.le.trans unit)
  exact (grid.width_le_displacement leaf axis).trans_lt
    (Arithmetic.add_lt_add_left_direct (shift.trans_lt grid.small) _)

/-- An extra complete round absorbs the admitted movement of the original knots.

The actual perturbation may change individual leaf widths. If its
tolerance is at most one and at most the corresponding unshifted width,
each actual moved leaf fits the previous round's width in that coordinate.
-/
public theorem width_le_round {depth : Nat}
    (grid : Perturbed (Box.Partition.bisect (Box.Partition.roundSchedule (depth + 1)) box) equation tolerance)
    (unit : tolerance ≤ 1)
    (small : ∀ axis, tolerance ≤ (1 / 2 : Rational) ^ (depth + 1) * (box.axis axis).width)
    (leaf : Fin grid.moved.partition.leaves.length) (axis : Fin 3) :
    ((grid.moved.partition.leaves.get leaf).axis axis).width ≤ (1 / 2 : Rational) ^ depth * (box.axis axis).width := by
  let source := Box.Partition.bisect (Box.Partition.roundSchedule (depth + 1)) box
  let old := grid.moved.originalLeaf leaf
  have previous := Box.Partition.round_leaf_width (depth + 1) box _ axis (List.get_mem source.leaves old)
  have moved := (grid.width_lt_add_tolerance unit leaf axis).le
  rw [previous] at moved
  exact moved.trans ((Arithmetic.add_le_add_direct le_rfl (small axis)).trans_eq (by
    rw [pow_succ]
    let unitWidth := (1 / 2 : Rational) ^ depth * (box.axis axis).width
    calc
      _ = ((1 / 2 : Rational) + 1 / 2) * unitWidth := by unfold unitWidth; ring1
      _ = _ := by rw [show (1 / 2 : Rational) + 1 / 2 = 1 by decide +kernel, one_mul]))

/-- The clearance pays the exact local vertex reading used by the ordinary section checker. -/
public theorem margin_le_reading (grid : Perturbed source equation tolerance)
    (leaf : Fin grid.moved.partition.leaves.length) (index : Fin 6) (slot : Fin 4) :
    grid.vertexMargin ≤ Purelib.Data.Rat.Fraction.abs ((grid.samples.readings leaf index).value slot) := by
  rw [grid.samples.readings_value]
  exact grid.margin_le _

/-- Every actual target staircase vertex has nonzero original polynomial value. -/
public theorem nonzero (grid : Perturbed source equation tolerance)
    (leaf : Fin grid.moved.partition.leaves.length) (index : Fin 6) (slot : Fin 4) :
    spatialEval equation ((grid.moved.partition.leaves.get leaf).tetrahedronVertices index slot) ≠ 0 := by
  intro zero
  have bound := grid.margin_le_reading leaf index slot
  rw [(grid.samples.readings leaf index).value_eq slot, zero,
    show Purelib.Data.Rat.Fraction.abs (0 : Rational) = 0 by decide +kernel] at bound
  exact grid.margin_pos.2 bound

end Perturbed

/-- Perturb all original cuts of a stored partition using the same checked original vertex bank.

Original shared knots use the same coordinate map even when they occur
in different branches. The original outer box and the order of the
actual leaf occurrences are retained.
-/
public def perturbPartition {boundaryPartition : BoundaryPartition box}
    (boundary : BoundaryInspection equation boundaryPartition) (ready : boundary.Ready)
    (source : box.Partition) (tolerance : Rational) (positive : 0 < tolerance) :
    Perturbed source equation tolerance := by
  let ambient := AmbientVertices.ofPartition source
  let input := fun index => spatialCoordinate (ambient.proposal.positions index)
  let originals := List.ofFn input
  have contained : ∀ entry ∈ originals, box.Contains entry := by
    intro entry member
    obtain ⟨index, same⟩ := mem_ofFn.mp member
    obtain ⟨cell, slot, used⟩ := AmbientVertices.ofPartition_corner_surjective source index
    have read : ambient.proposal.positions index = vertices source cell slot :=
      used ▸ ambient.vertex_eq cell slot
    rw [← same]
    change box.Contains (spatialCoordinate (ambient.proposal.positions index))
    rw [read, ← mkDivMod_divNat_modNat cell, vertices_mkDivMod]
    exact vertex_contained source (divNat cell) (modNat cell) slot
  let saved := selectWithInterior boundary ready originals contained tolerance positive
  let mapping := coordinate box equation saved.val
  let originalCorner (leaf : Fin source.leaves.length) (index : Fin 6) (slot : Fin 4) :=
    ambient.proposal.corner (Fin.mkDivMod leaf index) slot
  have readCorner (leaf : Fin source.leaves.length) (index : Fin 6) (slot : Fin 4) (axis : Fin 3) :
      input (originalCorner leaf index slot) axis = (source.leaves.get leaf).tetrahedronCoordinate index axis slot := by
    change spatialCoordinate (ambient.proposal.positions (originalCorner leaf index slot)) axis = _
    have same : ambient.proposal.positions (originalCorner leaf index slot) =
        vertices source (Fin.mkDivMod leaf index) slot := ambient.vertex_eq _ _
    rw [same, vertices_mkDivMod, vertex_coordinate]
  have member (index : Fin ambient.proposal.count) : input index ∈ originals :=
    mem_ofFn.mpr ⟨index, rfl⟩
  have knot (index : Fin ambient.proposal.count) (axis : Fin 3) : Knot box mapping axis (input index axis) := by
    refine ⟨contained (input index) (member index) axis, ?_⟩
    intro movable
    have bound := (saved.property.2.2 (input index) (member index)).2.2 axis movable
    rw [point_coordinate] at bound
    exact bound
  have endpoints : ∀ cell ∈ source.leaves, ∀ axis upper, Knot box mapping axis (cell.endpoint axis upper) := by
    intro cell occurrence axis upper
    obtain ⟨leaf, same⟩ := List.mem_iff_get.mp occurrence
    let slot : Fin 4 := if upper then 3 else 0
    let corner := originalCorner leaf 0 slot
    have read : input corner axis = cell.endpoint axis upper := by
      change input (originalCorner leaf 0 slot) axis = _
      rw [readCorner, same]
      exact cell.tetrahedronCoordinate_endpoint 0 axis upper
    exact read ▸ knot corner axis
  let lifted := Box.Partition.transport mapping (coordinate_order saved.property.1) source box
    (outer_endpoints equation box saved.val) endpoints
  let movedPoint := fun index => point box equation saved.val (input index)
  let positions := fun index : Fin ambient.proposal.count =>
    (⟨movedPoint index 0, movedPoint index 1, movedPoint index 2⟩ : Vector3 Rational)
  let proposed : AmbientProposal lifted.partition :=
    ⟨ambient.proposal.count, positions, fun cell slot =>
      originalCorner (lifted.originalLeaf (divNat cell)) (modNat cell) slot⟩
  have position_coordinate (index : Fin ambient.proposal.count) (axis : Fin 3) :
      spatialCoordinate (positions index) axis = movedPoint index axis :=
    spatialCoordinate_assembled (movedPoint index) axis
  have distinct : ∀ first last, proposed.Unique first last := by
    intro first last same
    apply ambient.unique
    have scalar (axis : Fin 3) : input first axis = input last axis := by
      have mapped : positions first = positions last := same
      have component := congrArg (fun location => spatialCoordinate location axis) mapped
      rw [position_coordinate first, position_coordinate last] at component
      change point box equation saved.val (input first) axis =
        point box equation saved.val (input last) axis at component
      rw [point_coordinate, point_coordinate] at component
      exact coordinate_injective saved.property.1 axis (knot first axis) (knot last axis) component
    apply Vector3.ext
    · exact scalar 0
    · exact scalar 1
    · exact scalar 2
  have agrees : ∀ cell slot, proposed.Matches cell slot := by
    intro cell slot
    let leaf := divNat cell
    let index := modNat cell
    let oldLeaf := lifted.originalLeaf leaf
    let oldIndex := originalCorner oldLeaf index slot
    have matched := lifted.leaf_endpoints oldLeaf
    rw [lifted.leaf_originalLeaf leaf] at matched
    let newCell := lifted.partition.leaves.get leaf
    have read : vertices lifted.partition cell slot = newCell.tetrahedronVertices index slot := by
      rw [← mkDivMod_divNat_modNat cell, vertices_mkDivMod]
    have scalar (axis : Fin 3) :
        spatialCoordinate (positions oldIndex) axis =
          spatialCoordinate (newCell.tetrahedronVertices index slot) axis := by
      rw [position_coordinate, vertex_coordinate]
      change point box equation saved.val (input (originalCorner oldLeaf index slot)) axis = _
      rw [point_coordinate, readCorner]
      exact (Box.tetrahedronCoordinate_transport mapping matched index axis slot).symm
    change positions oldIndex = vertices lifted.partition cell slot
    rw [read]
    apply Vector3.ext
    · exact scalar 0
    · exact scalar 1
    · exact scalar 2
  let checked : AmbientVertices lifted.partition := ⟨proposed, distinct, agrees⟩
  let readings := checked.sample equation
  have nonzero (index : Fin checked.proposal.count) : readings.values.get index ≠ 0 := by
    rw [readings.value_eq]
    change spatialEval equation (positions index) ≠ 0
    exact (spatialEval_coordinates equation (movedPoint index)).symm ▸
      (saved.property.2.2 (input index) (member index)).2.1
  let magnitudes := List.ofFn (fun index : Fin checked.proposal.count =>
    Purelib.Data.Rat.Fraction.abs (readings.values.get index))
  let margin := positiveMinimum magnitudes
  have marginPositive : 0 < margin := positiveMinimum_pos magnitudes (fun value occurrence => by
    obtain ⟨index, equal⟩ := mem_ofFn.mp occurrence
    exact equal ▸ abs_pos_direct (nonzero index))
  refine ⟨ambient, saved.val, lifted, checked, readings, margin,
    ⟨saved.property.1, saved.property.2.1, rfl, ?_, marginPositive, ?_⟩⟩
  · intro leaf index slot
    change (originalCorner (lifted.originalLeaf (divNat (Fin.mkDivMod (lifted.leaf leaf) index)))
      (modNat (Fin.mkDivMod (lifted.leaf leaf) index)) slot).val = (originalCorner leaf index slot).val
    rw [divNat_mkDivMod, modNat_mkDivMod, lifted.originalLeaf_leaf]
  · intro index
    exact positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨index, rfl⟩)

end Purelib.Geometry.Surfaces.Implicit.GridPerturbation
