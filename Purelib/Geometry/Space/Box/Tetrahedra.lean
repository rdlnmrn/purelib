module

public import Purelib.Geometry.Space.Box.Basic
public import Purelib.Geometry.Space.Tetrahedron.Fiber
public import Purelib.Geometry.Space.Tetrahedron.Orientation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Tetrahedra of a rational box

The six orders of the normalized coordinates give six tetrahedra on the
diagonal between the all-lower and all-upper corners. The coordinate
differences in a sorted order give the exact barycentric location of
each point of a proper box.
-/

namespace Purelib.Geometry.Space.Box

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

set_option genInjectivity false in
/-- A permutation of the three coordinate axes, read in increasing order. -/
public structure AxisOrder where
  first : Fin 3
  second : Fin 3
  third : Fin 3
  first_ne_second : first ≠ second
  first_ne_third : first ≠ third
  second_ne_third : second ≠ third
  complete : ∀ axis, axis = first ∨ axis = second ∨ axis = third

/-- The six coordinate orders of a single box, in lexicographic order. -/
@[expose] public def orderAt (index : Fin 6) : AxisOrder :=
  match index.val with
  | 0 => ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩
  | 1 => ⟨0, 2, 1, by decide, by decide, by decide, by decide⟩
  | 2 => ⟨1, 0, 2, by decide, by decide, by decide, by decide⟩
  | 3 => ⟨1, 2, 0, by decide, by decide, by decide, by decide⟩
  | 4 => ⟨2, 0, 1, by decide, by decide, by decide, by decide⟩
  | _ => ⟨2, 1, 0, by decide, by decide, by decide, by decide⟩

/-- Select one of the original six cells by weak comparison of its coordinate readings. -/
private def sortOrder (value : Fin 3 → Rational) :
    { index : Fin 6 //
      value (orderAt index).first ≤ value (orderAt index).second ∧
      value (orderAt index).second ≤ value (orderAt index).third } :=
  if first : value 0 ≤ value 1 then
    if last : value 1 ≤ value 2 then
      ⟨0, first, last⟩
    else if middle : value 0 ≤ value 2 then
      ⟨1, middle, (Basic.le_total (value 1) (value 2)).resolve_left last⟩
    else
      ⟨4, (Basic.le_total (value 0) (value 2)).resolve_left middle, first⟩
  else
    let reverse := (Basic.le_total (value 0) (value 1)).resolve_left first
    if last : value 0 ≤ value 2 then
      ⟨2, reverse, last⟩
    else if middle : value 1 ≤ value 2 then
      ⟨3, middle, (Basic.le_total (value 0) (value 2)).resolve_left last⟩
    else
      ⟨5, (Basic.le_total (value 1) (value 2)).resolve_left middle, reverse⟩

/-- Read one coordinate of a corner along the path that raises the largest coordinate first. -/
@[expose] public def vertexCoordinate (box : Box) (order : AxisOrder) (axis : Fin 3) : Fin 4 → Rational :=
  let bounds := box.axis axis
  Fin.cases bounds.lower fun tail =>
    Fin.cases (if axis = order.third then bounds.upper else bounds.lower) (fun rest =>
      Fin.cases (if axis = order.first then bounds.lower else bounds.upper) (fun _ => bounds.upper) rest) tail

/-- Read an original corner in the specified coordinate of the chosen tetrahedron. -/
@[expose] public def tetrahedronCoordinate (box : Box) (index : Fin 6) (axis : Fin 3) (vertex : Fin 4) : Rational :=
  vertexCoordinate box (orderAt index) axis vertex

/-- The original lower and upper vertex slots of a staircase edge in the specified coordinate. -/
public def tetrahedronAxisEdge (index : Fin 6) (axis : Fin 3) : Fin 4 × Fin 4 :=
  let order := orderAt index
  if axis = order.first then (2, 3)
  else if axis = order.second then (1, 2)
  else (0, 1)

/-- The least normalized coordinate uses the final original staircase edge. -/
private theorem tetrahedronAxisEdge_first (index : Fin 6) :
    tetrahedronAxisEdge index (orderAt index).first = (2, 3) := by
  change (if (orderAt index).first = (orderAt index).first then (2, 3) else _) = _
  rw [ite_eq_left (Eq.refl _)]

/-- The middle normalized coordinate uses the middle original staircase edge. -/
private theorem tetrahedronAxisEdge_second (index : Fin 6) :
    tetrahedronAxisEdge index (orderAt index).second = (1, 2) := by
  let order := orderAt index
  change (if order.second = order.first then (2, 3) else
    if order.second = order.second then (1, 2) else (0, 1)) = _
  rw [ite_eq_right order.first_ne_second.symm, ite_eq_left (Eq.refl _)]

/-- The greatest normalized coordinate uses the initial original staircase edge. -/
private theorem tetrahedronAxisEdge_third (index : Fin 6) :
    tetrahedronAxisEdge index (orderAt index).third = (0, 1) := by
  let order := orderAt index
  change (if order.third = order.first then (2, 3) else
    if order.third = order.second then (1, 2) else (0, 1)) = _
  rw [ite_eq_right order.first_ne_third.symm, ite_eq_right order.second_ne_third.symm]

/-- The chosen original staircase edge raises only its specified coordinate, by the full leaf width. -/
public theorem tetrahedronAxisEdge_gap (box : Box) (index : Fin 6) (axis other : Fin 3) :
    let edge := tetrahedronAxisEdge index axis
    box.tetrahedronCoordinate index other edge.2 - box.tetrahedronCoordinate index other edge.1 =
      if other = axis then (box.axis axis).width else 0 := by
  let order := orderAt index
  rcases order.complete axis with same | same | same
  · subst axis
    have edge : tetrahedronAxisEdge index order.first = ((2, 3) : Fin 4 × Fin 4) :=
      tetrahedronAxisEdge_first index
    dsimp only
    rw [edge]
    change (box.axis other).upper - (if other = order.first then (box.axis other).lower else
      (box.axis other).upper) = if other = order.first then (box.axis order.first).width else 0
    by_cases aligned : other = order.first
    · subst other
      rw [ite_eq_left (Eq.refl _), ite_eq_left (Eq.refl _)]
      rfl
    · rw [ite_eq_right aligned, ite_eq_right aligned, sub_self]
  · subst axis
    have edge : tetrahedronAxisEdge index order.second = ((1, 2) : Fin 4 × Fin 4) :=
      tetrahedronAxisEdge_second index
    dsimp only
    rw [edge]
    change (if other = order.first then (box.axis other).lower else (box.axis other).upper) -
      (if other = order.third then (box.axis other).upper else (box.axis other).lower) =
        if other = order.second then (box.axis order.second).width else 0
    rcases order.complete other with aligned | aligned | aligned
    · subst other
      rw [ite_eq_left (Eq.refl _), ite_eq_right order.first_ne_third, ite_eq_right order.first_ne_second, sub_self]
    · subst other
      rw [ite_eq_right order.first_ne_second.symm, ite_eq_right order.second_ne_third, ite_eq_left (Eq.refl _)]
      rfl
    · subst other
      rw [ite_eq_right order.first_ne_third.symm, ite_eq_left (Eq.refl _),
        ite_eq_right order.second_ne_third.symm, sub_self]
  · subst axis
    have edge : tetrahedronAxisEdge index order.third = ((0, 1) : Fin 4 × Fin 4) :=
      tetrahedronAxisEdge_third index
    dsimp only
    rw [edge]
    change (if other = order.third then (box.axis other).upper else (box.axis other).lower) - (box.axis other).lower =
      if other = order.third then (box.axis order.third).width else 0
    by_cases aligned : other = order.third
    · subst other
      rw [ite_eq_left (Eq.refl _), ite_eq_left (Eq.refl _)]
      rfl
    · rw [ite_eq_right aligned, ite_eq_right aligned, sub_self]

/-- The first and last staircase corners read the original box endpoints on each axis. -/
public theorem tetrahedronCoordinate_endpoint (box : Box) (index : Fin 6) (axis : Fin 3) (upper : Bool) :
    box.tetrahedronCoordinate index axis (if upper then 3 else 0) = box.endpoint axis upper := by
  cases upper
  · exact (box.endpoint_lower axis).symm
  · exact (box.endpoint_upper axis).symm

/-- A staircase corner chooses one endpoint of its axis, independently of the box. -/
public theorem tetrahedronCoordinate_chooseEndpoint (index : Fin 6) (axis : Fin 3) (vertex : Fin 4) :
    ∃ upper : Bool, ∀ box : Box, box.tetrahedronCoordinate index axis vertex = box.endpoint axis upper := by
  have slots : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide +kernel
  rcases slots vertex with equal | equal | equal | equal <;> subst vertex
  · exact ⟨false, fun box => (box.endpoint_lower axis).symm⟩
  · by_cases choosesUpper : axis = (orderAt index).third
    · refine ⟨true, fun box => ?_⟩
      change (if axis = (orderAt index).third then (box.axis axis).upper else (box.axis axis).lower) = _
      rw [ite_eq_left choosesUpper, box.endpoint_upper]
    · refine ⟨false, fun box => ?_⟩
      change (if axis = (orderAt index).third then (box.axis axis).upper else (box.axis axis).lower) = _
      rw [ite_eq_right choosesUpper, box.endpoint_lower]
  · by_cases choosesLower : axis = (orderAt index).first
    · refine ⟨false, fun box => ?_⟩
      change (if axis = (orderAt index).first then (box.axis axis).lower else (box.axis axis).upper) = _
      rw [ite_eq_left choosesLower, box.endpoint_lower]
    · refine ⟨true, fun box => ?_⟩
      change (if axis = (orderAt index).first then (box.axis axis).lower else (box.axis axis).upper) = _
      rw [ite_eq_right choosesLower, box.endpoint_upper]
  · exact ⟨true, fun box => (box.endpoint_upper axis).symm⟩

/-- Coordinatewise endpoint transport reads through each original staircase corner. -/
public theorem tetrahedronCoordinate_transport {source target : Box} (mapping : Fin 3 → Rational → Rational)
    (matched : ∀ axis upper, target.endpoint axis upper = mapping axis (source.endpoint axis upper))
    (index : Fin 6) (axis : Fin 3) (vertex : Fin 4) :
    target.tetrahedronCoordinate index axis vertex = mapping axis (source.tetrahedronCoordinate index axis vertex) := by
  have lower : (target.axis axis).lower = mapping axis (source.axis axis).lower := by
    have same := matched axis false
    rw [Box.endpoint_lower, Box.endpoint_lower] at same
    exact same
  have upper : (target.axis axis).upper = mapping axis (source.axis axis).upper := by
    have same := matched axis true
    rw [Box.endpoint_upper, Box.endpoint_upper] at same
    exact same
  have choices : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide +kernel
  rcases choices vertex with equal | equal | equal | equal <;> cases equal
  · exact lower
  · change (if axis = (orderAt index).third then (target.axis axis).upper else (target.axis axis).lower) =
      mapping axis (if axis = (orderAt index).third then (source.axis axis).upper else (source.axis axis).lower)
    by_cases same : axis = (orderAt index).third
    · rw [ite_eq_left same, ite_eq_left same]
      exact upper
    · rw [ite_eq_right same, ite_eq_right same]
      exact lower
  · change (if axis = (orderAt index).first then (target.axis axis).lower else (target.axis axis).upper) =
      mapping axis (if axis = (orderAt index).first then (source.axis axis).lower else (source.axis axis).upper)
    by_cases same : axis = (orderAt index).first
    · rw [ite_eq_left same, ite_eq_left same]
      exact lower
    · rw [ite_eq_right same, ite_eq_right same]
      exact upper
  · exact upper

/-- The original corners of one of the six tetrahedra of this box.

Each corner path raises a single coordinate at each step, beginning at the
all-lower corner and ending at the all-upper corner.
-/
@[expose] public def tetrahedronVertices (box : Box) (index : Fin 6) (vertex : Fin 4) : Vector3 Rational :=
  ⟨box.tetrahedronCoordinate index 0 vertex,
    box.tetrahedronCoordinate index 1 vertex,
    box.tetrahedronCoordinate index 2 vertex⟩

/-- The vector's three components read the same original coordinates as the scalar construction. -/
public theorem tetrahedronVertices_eq (box : Box) (index : Fin 6) (vertex : Fin 4) :
    box.tetrahedronVertices index vertex =
      ⟨box.tetrahedronCoordinate index 0 vertex, box.tetrahedronCoordinate index 1 vertex,
        box.tetrahedronCoordinate index 2 vertex⟩ := by
  unfold tetrahedronVertices
  rfl

/-- A tetrahedral position reads the same affine combination in each original box coordinate. -/
public theorem tetrahedron_position_eq (box : Box) (index : Fin 6) (point : Barycentric) :
    point.position (box.tetrahedronVertices index) =
      ⟨point.affine (box.tetrahedronCoordinate index 0),
        point.affine (box.tetrahedronCoordinate index 1),
        point.affine (box.tetrahedronCoordinate index 2)⟩ := by
  have reads (coordinate : Vector3 Rational → Rational) (axis : Fin 3)
      (readback : ∀ vertex, coordinate (box.tetrahedronVertices index vertex) =
        box.tetrahedronCoordinate index axis vertex) :
      point.affine (fun vertex => coordinate (box.tetrahedronVertices index vertex)) =
        point.affine (box.tetrahedronCoordinate index axis) :=
    sumFin_congr (fun vertex => congrArg (fun value => point.weight vertex * value) (readback vertex))
  exact Vector3.ext
    (reads Vector3.t 0 (fun vertex => congrArg Vector3.t (box.tetrahedronVertices_eq index vertex)))
    (reads Vector3.r 1 (fun vertex => congrArg Vector3.r (box.tetrahedronVertices_eq index vertex)))
    (reads Vector3.s 2 (fun vertex => congrArg Vector3.s (box.tetrahedronVertices_eq index vertex)))

/-- Each corner of each tetrahedron is an original corner of the box. -/
public theorem tetrahedronCoordinate_contains (box : Box) (index : Fin 6) (axis : Fin 3) (vertex : Fin 4) :
    (box.axis axis).Contains (box.tetrahedronCoordinate index axis vertex) := by
  have choices : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide
  let bounds := box.axis axis
  have lower : bounds.Contains bounds.lower := ⟨le_rfl, bounds.valid⟩
  have upper : bounds.Contains bounds.upper := ⟨bounds.valid, le_rfl⟩
  rcases choices vertex with equal | equal | equal | equal <;> cases equal
  · exact lower
  · change (box.axis axis).Contains (if axis = (orderAt index).third then
        (box.axis axis).upper else (box.axis axis).lower)
    split
    · exact upper
    · exact lower
  · change (box.axis axis).Contains (if axis = (orderAt index).first then
        (box.axis axis).lower else (box.axis axis).upper)
    split
    · exact lower
    · exact upper
  · exact upper

/-- Every point of an original tetrahedron is contained in the box. -/
public theorem tetrahedron_contains (box : Box) (index : Fin 6) (point : Barycentric) :
    box.Contains (fun axis => point.affine (box.tetrahedronCoordinate index axis)) := by
  intro axis
  have lower := sumFin_le (fun vertex => Arithmetic.mul_le_mul_of_nonneg_left_direct
    (tetrahedronCoordinate_contains box index axis vertex).1 (point.nonnegative vertex))
  have upper := sumFin_le (fun vertex => Arithmetic.mul_le_mul_of_nonneg_left_direct
    (tetrahedronCoordinate_contains box index axis vertex).2 (point.nonnegative vertex))
  rw [sumFin_mul_right point.weight (box.axis axis).lower, point.total, one_mul] at lower
  rw [sumFin_mul_right point.weight (box.axis axis).upper, point.total, one_mul] at upper
  exact ⟨lower, upper⟩

/-- Divide a coordinate's displacement from the lower endpoint by the interval width. -/
private def normalize (box : Box) (point : Fin 3 → Rational) (axis : Fin 3) : Rational :=
  (point axis - (box.axis axis).lower) / ((box.axis axis).upper - (box.axis axis).lower)

/-- The normalized coordinate increment divides the physical increment by the original axis width. -/
private theorem normalize_sub (box : Box) (first last : Fin 3 → Rational) (axis : Fin 3) :
    normalize box last axis - normalize box first axis = (last axis - first axis) / (box.axis axis).width := by
  unfold normalize
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  change _ = (last axis - first axis) * ((box.axis axis).upper - (box.axis axis).lower)⁻¹
  ring1

/-- The normalized coordinate runs from zero to one on a proper box. -/
private theorem normalize_bounds {box : Box} {point : Fin 3 → Rational}
    (proper : box.Proper) (inside : box.Contains point) (axis : Fin 3) :
    0 ≤ normalize box point axis ∧ normalize box point axis ≤ 1 := by
  have widthPositive := Arithmetic.sub_pos_direct (proper axis)
  constructor
  · exact Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct (inside axis).1) widthPositive.le
  · apply (Field.div_le_iff_pos widthPositive).2
    rw [one_mul]
    exact Arithmetic.sub_le_sub_right_direct (inside axis).2 _

/-- Recompose a coordinate from the same interval displacement used to normalize it. -/
private theorem normalize_recompose {box : Box} (point : Fin 3 → Rational)
    (proper : box.Proper) (axis : Fin 3) :
    (box.axis axis).lower + normalize box point axis * ((box.axis axis).upper - (box.axis axis).lower) =
      point axis := by
  unfold normalize
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct (proper axis)).ne']
  ring1

/-- On four vertices the affine sum reads each original weight once. -/
private theorem sumFour (values : Fin 4 → Rational) :
    sumFin values = values 0 + values 1 + values 2 + values 3 := by
  rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
  change values 0 + (values 1 + (values 2 + (values 3 + 0))) = _
  ring1

/-- The fraction of barycentric mass carried by the raised corners of a coordinate. -/
private def raisedMass (order : AxisOrder) (point : Barycentric) (axis : Fin 3) : Rational :=
  if axis = order.first then point.weight 3
  else if axis = order.second then point.weight 2 + point.weight 3
  else point.weight 1 + point.weight 2 + point.weight 3

/-- Each coordinate is its lower endpoint plus the width scaled by its raised mass. -/
private theorem affine_eq_raisedMass (box : Box) (order : AxisOrder) (point : Barycentric) (axis : Fin 3) :
    point.affine (vertexCoordinate box order axis) =
      (box.axis axis).lower + raisedMass order point axis * ((box.axis axis).upper - (box.axis axis).lower) := by
  have total : point.weight 0 + point.weight 1 + point.weight 2 + point.weight 3 = 1 :=
    (sumFour point.weight).symm.trans point.total
  let bounds := box.axis axis
  change (sumFin fun vertex => point.weight vertex * vertexCoordinate box order axis vertex) = _
  rw [sumFour]
  change point.weight 0 * bounds.lower +
      point.weight 1 * (if axis = order.third then bounds.upper else bounds.lower) +
    point.weight 2 * (if axis = order.first then bounds.lower else bounds.upper) +
    point.weight 3 * bounds.upper =
      bounds.lower + raisedMass order point axis * (bounds.upper - bounds.lower)
  calc
    _ = (point.weight 0 + point.weight 1 + point.weight 2 + point.weight 3) * bounds.lower +
        raisedMass order point axis * (bounds.upper - bounds.lower) := by
      unfold raisedMass
      rcases order.complete axis with same | same | same
      · subst axis
        have same : order.first = order.first := rfl
        rw [ite_eq_right order.first_ne_third, ite_eq_left same, ite_eq_left same]
        ring1
      · subst axis
        have different := Ne.symm order.first_ne_second
        rw [ite_eq_right order.second_ne_third, ite_eq_right different, ite_eq_right different,
          ite_eq_left (show order.second = order.second from rfl)]
        ring1
      · subst axis
        have different := Ne.symm order.first_ne_third
        rw [ite_eq_left (show order.third = order.third from rfl), ite_eq_right different, ite_eq_right different,
          ite_eq_right (Ne.symm order.second_ne_third)]
        ring1
    _ = _ := by
      rw [total, one_mul]

/-- Equal sums with the same right summand have the same left summand. -/
private theorem cancelRight {left right addend : Rational} (same : left + addend = right + addend) :
    left = right := by
  calc
    left = (left + addend) - addend := by ring1
    _ = (right + addend) - addend := congrArg (fun value => value - addend) same
    _ = right := by ring1

/-- The original tetrahedron's barycentric coordinates are unique.

Equality of the three ambient coordinates fixes the masses on the raised
corners. The differences of those masses, together with their total,
recover the four original weights.
-/
public theorem tetrahedron_weight_unique (box : Box) (proper : box.Proper) (index : Fin 6)
    {left right : Barycentric}
    (same : ∀ axis, left.affine (box.tetrahedronCoordinate index axis) =
      right.affine (box.tetrahedronCoordinate index axis)) (vertex : Fin 4) :
    left.weight vertex = right.weight vertex := by
  let order := orderAt index
  have equalMass (axis : Fin 3) : raisedMass order left axis = raisedMass order right axis := by
    have equal := same axis
    change left.affine (vertexCoordinate box order axis) = right.affine (vertexCoordinate box order axis) at equal
    rw [affine_eq_raisedMass, affine_eq_raisedMass] at equal
    have scaled := congrArg (fun value => value - (box.axis axis).lower) equal
    have cancel (value : Rational) : (box.axis axis).lower + value - (box.axis axis).lower = value := by ring1
    rw [cancel, cancel] at scaled
    have positive := Arithmetic.sub_pos_direct (proper axis)
    exact Basic.le_antisymm _ _ (Arithmetic.le_of_mul_le_mul_right_direct scaled.le positive)
      (Arithmetic.le_of_mul_le_mul_right_direct scaled.symm.le positive)
  have atFirst := equalMass order.first
  unfold raisedMass at atFirst
  have firstSelf : order.first = order.first := rfl
  rw [ite_eq_left firstSelf, ite_eq_left firstSelf] at atFirst
  have atSecond := equalMass order.second
  unfold raisedMass at atSecond
  have secondDifferent := Ne.symm order.first_ne_second
  have secondSelf : order.second = order.second := rfl
  rw [ite_eq_right secondDifferent, ite_eq_right secondDifferent,
    ite_eq_left secondSelf, ite_eq_left secondSelf] at atSecond
  rw [atFirst] at atSecond
  have secondWeight : left.weight 2 = right.weight 2 := cancelRight atSecond
  have atThird := equalMass order.third
  unfold raisedMass at atThird
  have thirdNotFirst := Ne.symm order.first_ne_third
  have thirdNotSecond := Ne.symm order.second_ne_third
  rw [ite_eq_right thirdNotFirst, ite_eq_right thirdNotFirst, ite_eq_right thirdNotSecond, ite_eq_right thirdNotSecond,
    atFirst, secondWeight] at atThird
  have thirdWeight : left.weight 1 = right.weight 1 := cancelRight (cancelRight atThird)
  have all : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide
  rcases all vertex with equal | equal | equal | equal <;> cases equal
  · have leftTotal := (sumFour left.weight).symm.trans left.total
    have rightTotal := (sumFour right.weight).symm.trans right.total
    rw [atFirst, secondWeight, thirdWeight] at leftTotal
    exact cancelRight (cancelRight (cancelRight (leftTotal.trans rightTotal.symm)))
  · exact thirdWeight
  · exact secondWeight
  · exact atFirst

/-- Each actual position in a proper box tetrahedron has unique barycentric weights. -/
public theorem tetrahedron_weight_unique_of_position_eq (box : Box) (proper : box.Proper) (index : Fin 6)
    {left right : Barycentric}
    (same : left.position (box.tetrahedronVertices index) = right.position (box.tetrahedronVertices index))
    (vertex : Fin 4) : left.weight vertex = right.weight vertex := by
  apply box.tetrahedron_weight_unique proper index _ vertex
  rw [box.tetrahedron_position_eq index left, box.tetrahedron_position_eq index right] at same
  intro axis
  have all : ∀ direction : Fin 3, direction = 0 ∨ direction = 1 ∨ direction = 2 := by decide
  rcases all axis with equal | equal | equal <;> cases equal
  · exact congrArg Vector3.t same
  · exact congrArg Vector3.r same
  · exact congrArg Vector3.s same

/-- The successive gaps between the ordered coordinates give barycentric weights. -/
private def sortedWeights (first second third : Rational) : Fin 4 → Rational :=
  Fin.cases (1 - third) fun rest =>
    Fin.cases (third - second) (fun tail => Fin.cases (second - first) (fun _ => first) tail) rest

/-- Each coordinate gap is nonnegative and the four gaps sum to one. -/
private def orderedBarycentric {first second third : Rational}
    (firstNonnegative : 0 ≤ first) (firstOrdered : first ≤ second)
    (lastOrdered : second ≤ third) (lastBound : third ≤ 1) : Barycentric where
  weight := sortedWeights first second third
  nonnegative index := by
    have all : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide
    rcases all index with equal | equal | equal | equal
    · exact equal ▸ Arithmetic.sub_nonneg_direct lastBound
    · exact equal ▸ Arithmetic.sub_nonneg_direct lastOrdered
    · exact equal ▸ Arithmetic.sub_nonneg_direct firstOrdered
    · exact equal ▸ firstNonnegative
  total := by
    rw [sumFour]
    change (1 - third) + (third - second) + (second - first) + first = 1
    ring1

/-- The four weights recompose a spatial coordinate on the original corner path. -/
private theorem orderedBarycentric_coordinate {box : Box} (point : Fin 3 → Rational)
    (proper : box.Proper) (inside : box.Contains point) (order : AxisOrder)
    (firstOrdered : normalize box point order.first ≤ normalize box point order.second)
    (lastOrdered : normalize box point order.second ≤ normalize box point order.third)
    (axis : Fin 3) :
    (orderedBarycentric (normalize_bounds proper inside order.first).1 firstOrdered lastOrdered
      (normalize_bounds proper inside order.third).2).affine (vertexCoordinate box order axis) =
      point axis := by
  change sumFin (fun slot =>
    sortedWeights (normalize box point order.first) (normalize box point order.second)
      (normalize box point order.third) slot * vertexCoordinate box order axis slot) = _
  rw [sumFour]
  apply Eq.trans _ (normalize_recompose point proper axis)
  let first := normalize box point order.first
  let second := normalize box point order.second
  let third := normalize box point order.third
  let bounds := box.axis axis
  change (1 - third) * bounds.lower +
      (third - second) * (if axis = order.third then bounds.upper else bounds.lower) +
    (second - first) * (if axis = order.first then bounds.lower else bounds.upper) +
    first * bounds.upper =
      bounds.lower + normalize box point axis * (bounds.upper - bounds.lower)
  rcases order.complete axis with same | same | same
  · subst axis
    rw [ite_eq_right order.first_ne_third, ite_eq_left (show order.first = order.first from rfl)]
    change _ = bounds.lower + first * (bounds.upper - bounds.lower)
    ring1
  · subst axis
    rw [ite_eq_right order.second_ne_third, ite_eq_right (Ne.symm order.first_ne_second)]
    change _ = bounds.lower + second * (bounds.upper - bounds.lower)
    ring1
  · subst axis
    rw [ite_eq_left (show order.third = order.third from rfl), ite_eq_right (Ne.symm order.first_ne_third)]
    change _ = bounds.lower + third * (bounds.upper - bounds.lower)
    ring1

set_option genInjectivity false in
/-- The location of an original box point in one of its six tetrahedra.

The index selects the same original corner path used by the barycentric
readback, including when the point lies on a common face.
-/
public structure TetrahedronLocation (box : Box) (point : Fin 3 → Rational) where
  /-- The original tetrahedron index. -/
  index : Fin 6
  /-- The weights on that tetrahedron's original corners. -/
  barycentric : Barycentric
  /-- The original point is recovered by taking the affine combination. -/
  readback : barycentric.position (box.tetrahedronVertices index) = ⟨point 0, point 1, point 2⟩

/-- The located affine combination returns each original coordinate. -/
public theorem TetrahedronLocation.readback_coordinate {box : Box} {point : Fin 3 → Rational}
    (located : box.TetrahedronLocation point) (axis : Fin 3) :
    located.barycentric.affine (box.tetrahedronCoordinate located.index axis) = point axis := by
  have read := (box.tetrahedron_position_eq located.index located.barycentric).symm.trans located.readback
  have all : ∀ direction : Fin 3, direction = 0 ∨ direction = 1 ∨ direction = 2 := by decide
  rcases all axis with same | same | same
  · rw [same]
    exact congrArg Vector3.t read
  · rw [same]
    exact congrArg Vector3.r read
  · rw [same]
    exact congrArg Vector3.s read

/-- Locate any point of a proper box in its six-tetrahedron subdivision. -/
public def locateTetrahedron (box : Box) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point) : box.TetrahedronLocation point :=
  let chosen := sortOrder (normalize box point)
  let order := orderAt chosen.val
  let barycentric := orderedBarycentric (normalize_bounds proper inside order.first).1
    chosen.property.1 chosen.property.2 (normalize_bounds proper inside order.third).2
  ⟨chosen.val, barycentric, by
    unfold Barycentric.position tetrahedronVertices tetrahedronCoordinate
    rw [orderedBarycentric_coordinate point proper inside order chosen.property.1 chosen.property.2 0,
      orderedBarycentric_coordinate point proper inside order chosen.property.1 chosen.property.2 1,
      orderedBarycentric_coordinate point proper inside order chosen.property.1 chosen.property.2 2]⟩

/-- The four signed coordinate gaps of the original tetrahedron at an arbitrary point.

The gaps use the existing corner order. For a point in that tetrahedron
these are its original barycentric weights.
-/
public def tetrahedronWeights (box : Box) (index : Fin 6) (point : Fin 3 → Rational) : Fin 4 → Rational :=
  let order := orderAt index
  sortedWeights (normalize box point order.first) (normalize box point order.second) (normalize box point order.third)

/-- The signed weight reading is the initial value plus the three normalized staircase increments. -/
private theorem weightedSteps (box : Box) (index : Fin 6) (point : Fin 3 → Rational)
    (values : Fin 4 → Rational) :
    let order := orderAt index
    sumFin (fun slot => box.tetrahedronWeights index point slot * values slot) =
      values 0 + normalize box point order.third * (values 1 - values 0) +
        normalize box point order.second * (values 2 - values 1) +
        normalize box point order.first * (values 3 - values 2) := by
  let order := orderAt index
  let a := normalize box point order.first
  let b := normalize box point order.second
  let c := normalize box point order.third
  dsimp only
  rw [sumFour]
  change (1 - c) * values 0 + (c - b) * values 1 + (b - a) * values 2 + a * values 3 =
    values 0 + c * (values 1 - values 0) + b * (values 2 - values 1) + a * (values 3 - values 2)
  ring1

/-- Along one coordinate, the original tetrahedral interpolant changes by the secant on its staircase edge.

The exact formula uses the same two original vertex slots for any two
points with identical remaining coordinates. It also holds for signed
weights outside the tetrahedron.
-/
public theorem tetrahedronAffine_axis_gap (box : Box) (index : Fin 6) (axis : Fin 3)
    (first last : Fin 3 → Rational) (same : ∀ other, other ≠ axis → first other = last other)
    (values : Fin 4 → Rational) :
    let edge := tetrahedronAxisEdge index axis
    sumFin (fun slot => box.tetrahedronWeights index last slot * values slot) -
      sumFin (fun slot => box.tetrahedronWeights index first slot * values slot) =
        ((last axis - first axis) / (box.axis axis).width) * (values edge.2 - values edge.1) := by
  let order := orderAt index
  have stays (other : Fin 3) (different : other ≠ axis) :
      normalize box first other = normalize box last other := by
    unfold normalize
    rw [same other different]
  dsimp only
  rw [weightedSteps, weightedSteps, ← box.normalize_sub]
  change _ = (normalize box last axis - normalize box first axis) *
    (values (tetrahedronAxisEdge index axis).2 - values (tetrahedronAxisEdge index axis).1)
  rcases order.complete axis with sameAxis | sameAxis | sameAxis
  · subst axis
    have edge : tetrahedronAxisEdge index order.first = ((2, 3) : Fin 4 × Fin 4) :=
      tetrahedronAxisEdge_first index
    rw [edge, stays _ order.first_ne_second.symm, stays _ order.first_ne_third.symm]
    ring1
  · subst axis
    have edge : tetrahedronAxisEdge index order.second = ((1, 2) : Fin 4 × Fin 4) :=
      tetrahedronAxisEdge_second index
    rw [edge, stays _ order.first_ne_second, stays _ order.second_ne_third.symm]
    ring1
  · subst axis
    have edge : tetrahedronAxisEdge index order.third = ((0, 1) : Fin 4 × Fin 4) :=
      tetrahedronAxisEdge_third index
    rw [edge, stays _ order.first_ne_third, stays _ order.second_ne_third]
    ring1

/-- Sum the reciprocal box widths in the original tetrahedron order, counting each gap contribution twice. -/
public def tetrahedronWeightSlopeRate (box : Box) (index : Fin 6) : Rational :=
  let order := orderAt index
  2 * (((box.axis order.first).width)⁻¹ + ((box.axis order.second).width)⁻¹ + ((box.axis order.third).width)⁻¹)

/-- A common spatial coordinate gap pays the sum of changes in all four original tetrahedron weights.

The two middle weights are differences of adjacent normalized coordinates.
Each normalized coordinate therefore enters twice in the displayed rate.
-/
public theorem tetrahedronWeightSlopeSum_le (box : Box) (proper : box.Proper) (index : Fin 6)
    (first last : Fin 3 → Rational) (gap : Rational)
    (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap) :
    sumFin (fun vertex => Fraction.abs (box.tetrahedronWeights index last vertex -
      box.tetrahedronWeights index first vertex)) ≤ box.tetrahedronWeightSlopeRate index * gap := by
  let order := orderAt index
  let δ := fun axis => normalize box last axis - normalize box first axis
  let pay := fun axis => gap * ((box.axis axis).width)⁻¹
  have normalized (axis : Fin 3) : Fraction.abs (δ axis) ≤ pay axis := by
    have positive : 0 < ((box.axis axis).width)⁻¹ :=
      Field.inv_pos_direct (Arithmetic.sub_pos_direct (proper axis))
    have linear : δ axis = (last axis - first axis) * ((box.axis axis).width)⁻¹ :=
      (box.normalize_sub first last axis).trans (Fraction.Field.div_eq_mul_inv_direct _ _)
    rw [linear, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative positive.le]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (close axis) positive.le
  let w := fun vertex => box.tetrahedronWeights index last vertex - box.tetrahedronWeights index first vertex
  have firstWeight : w 0 = -δ order.third := by
    change (1 - normalize box last order.third) - (1 - normalize box first order.third) = _
    dsimp only [δ]
    ring1
  have secondWeight : w 1 = δ order.third + -δ order.second := by
    change (normalize box last order.third - normalize box last order.second) -
      (normalize box first order.third - normalize box first order.second) = _
    dsimp only [δ]
    ring1
  have thirdWeight : w 2 = δ order.second + -δ order.first := by
    change (normalize box last order.second - normalize box last order.first) -
      (normalize box first order.second - normalize box first order.first) = _
    dsimp only [δ]
    ring1
  have lastWeight : w 3 = δ order.first := rfl
  change sumFin (fun vertex => Fraction.abs (w vertex)) ≤ _
  rw [sumFour, firstWeight, secondWeight, thirdWeight, lastWeight,
    Bounds.Abs.abs_neg_direct (δ order.third)]
  have middle (axis next : Fin 3) : Fraction.abs (δ axis + -δ next) ≤ pay axis + pay next := by
    apply (Bounds.Abs.abs_add_le_direct ..).trans
    rw [Bounds.Abs.abs_neg_direct]
    exact Arithmetic.add_le_add_direct (normalized axis) (normalized next)
  calc
    _ ≤ pay order.third + (pay order.third + pay order.second) +
      (pay order.second + pay order.first) + pay order.first :=
        Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct
            (Arithmetic.add_le_add_direct (normalized order.third) (middle order.third order.second))
            (middle order.second order.first))
          (normalized order.first)
    _ = _ := by
      dsimp only [pay, tetrahedronWeightSlopeRate, order]
      ring1

/-- Interpolate the original spatial segment at a rational clock. -/
@[expose] public def segmentPoint (first last : Fin 3 → Rational) (time : Rational) (axis : Fin 3) : Rational :=
  first axis + (last axis - first axis) * time

/-- Every original weight varies affinely along the exact original segment. -/
public theorem tetrahedronWeights_segment (box : Box) (index : Fin 6) (first last : Fin 3 → Rational)
    (time : Rational) (slot : Fin 4) :
    box.tetrahedronWeights index (segmentPoint first last time) slot =
      box.tetrahedronWeights index first slot +
        (box.tetrahedronWeights index last slot - box.tetrahedronWeights index first slot) * time := by
  have normalized (axis : Fin 3) :
      normalize box (segmentPoint first last time) axis =
        normalize box first axis + (normalize box last axis - normalize box first axis) * time := by
    simp only [normalize, segmentPoint, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  let order := orderAt index
  let top := fun point => 1 - normalize box point order.third
  let high := fun point => normalize box point order.third - normalize box point order.second
  let low := fun point => normalize box point order.second - normalize box point order.first
  let bottom := fun point => normalize box point order.first
  have all : ∀ position : Fin 4, position = 0 ∨ position = 1 ∨ position = 2 ∨ position = 3 := by decide
  rcases all slot with same | same | same | same <;> cases same
  · change top (segmentPoint first last time) = top first + (top last - top first) * time
    dsimp only [top]
    rw [normalized]
    ring1
  · change high (segmentPoint first last time) = high first + (high last - high first) * time
    dsimp only [high]
    rw [normalized, normalized]
    ring1
  · change low (segmentPoint first last time) = low first + (low last - low first) * time
    dsimp only [low]
    rw [normalized, normalized]
    ring1
  · exact normalized order.first

/-- Read the location in a specified original tetrahedron from its four nonnegative weight tests. -/
public def locateTetrahedronAt (box : Box) (proper : box.Proper) (index : Fin 6)
    (point : Fin 3 → Rational) (pass : ∀ slot, 0 ≤ box.tetrahedronWeights index point slot) :
    { located : box.TetrahedronLocation point // located.index = index } := by
  let order := orderAt index
  let first := normalize box point order.first
  let second := normalize box point order.second
  let third := normalize box point order.third
  have beginInside : 0 ≤ first := pass 3
  have firstOrdered : first ≤ second := Arithmetic.le_of_sub_nonneg_direct (pass 2)
  have lastOrdered : second ≤ third := Arithmetic.le_of_sub_nonneg_direct (pass 1)
  have endInside : third ≤ 1 := Arithmetic.le_of_sub_nonneg_direct (pass 0)
  have inside : box.Contains point := by
    intro axis
    have range : 0 ≤ normalize box point axis ∧ normalize box point axis ≤ 1 := by
      rcases order.complete axis with same | same | same <;> cases same
      · exact ⟨beginInside, firstOrdered.trans (lastOrdered.trans endInside)⟩
      · exact ⟨beginInside.trans firstOrdered, lastOrdered.trans endInside⟩
      · exact ⟨beginInside.trans (firstOrdered.trans lastOrdered), endInside⟩
    let width := (box.axis axis).upper - (box.axis axis).lower
    have widthNonnegative : 0 ≤ width := Arithmetic.sub_nonneg_direct (box.axis axis).valid
    have lower := Arithmetic.mul_le_mul_of_nonneg_right_direct range.1 widthNonnegative
    have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct range.2 widthNonnegative
    rw [zero_mul] at lower
    rw [one_mul] at upper
    change (box.axis axis).lower ≤ point axis ∧ point axis ≤ (box.axis axis).upper
    rw [← normalize_recompose point proper axis]
    have addLower := Arithmetic.add_le_add_direct (Basic.le_refl (box.axis axis).lower) lower
    have addUpper := Arithmetic.add_le_add_direct (Basic.le_refl (box.axis axis).lower) upper
    have lowerEq : (box.axis axis).lower + 0 = (box.axis axis).lower := by ring1
    have upperEq : (box.axis axis).lower + width = (box.axis axis).upper := by dsimp [width]; ring1
    rw [lowerEq] at addLower
    rw [upperEq] at addUpper
    exact ⟨addLower, addUpper⟩
  let barycentric := orderedBarycentric (normalize_bounds proper inside order.first).1
    firstOrdered lastOrdered (normalize_bounds proper inside order.third).2
  refine ⟨⟨index, barycentric, (box.tetrahedron_position_eq index barycentric).trans ?_⟩, rfl⟩
  exact Vector3.ext (orderedBarycentric_coordinate point proper inside order firstOrdered lastOrdered 0)
    (orderedBarycentric_coordinate point proper inside order firstOrdered lastOrdered 1)
    (orderedBarycentric_coordinate point proper inside order firstOrdered lastOrdered 2)

/-- The signed gap at an actual tetrahedral location is its original barycentric weight. -/
public theorem tetrahedronWeights_of_location (box : Box) (proper : box.Proper) {point : Fin 3 → Rational}
    (located : box.TetrahedronLocation point) (slot : Fin 4) :
    box.tetrahedronWeights located.index point slot = located.barycentric.weight slot := by
  let order := orderAt located.index
  let weights := located.barycentric.weight
  have normalized (axis : Fin 3) :
      normalize box point axis = raisedMass order located.barycentric axis := by
    let lower := (box.axis axis).lower
    let width := (box.axis axis).upper - lower
    have affine := (located.readback_coordinate axis).symm.trans
      (affine_eq_raisedMass box order located.barycentric axis)
    have same : lower + normalize box point axis * width =
        lower + raisedMass order located.barycentric axis * width :=
      (normalize_recompose point proper axis).trans affine
    apply Fraction.Field.mul_right_cancel_of_ne (c := width) (Arithmetic.sub_pos_direct (proper axis)).ne'
    calc
      _ = (lower + normalize box point axis * width) - lower := by ring1
      _ = (lower + raisedMass order located.barycentric axis * width) - lower :=
        congrArg (fun value => value - lower) same
      _ = _ := by ring1
  have first := normalized order.first
  have second := normalized order.second
  have third := normalized order.third
  rw [raisedMass, ite_eq_left (show order.first = order.first from rfl)] at first
  rw [raisedMass, ite_eq_right (Ne.symm order.first_ne_second),
    ite_eq_left (show order.second = order.second from rfl)] at second
  rw [raisedMass, ite_eq_right (Ne.symm order.first_ne_third), ite_eq_right (Ne.symm order.second_ne_third)] at third
  have all : ∀ position : Fin 4, position = 0 ∨ position = 1 ∨ position = 2 ∨ position = 3 := by decide
  rcases all slot with same | same | same | same <;> cases same
  · change 1 - normalize box point order.third = weights 0
    have total : weights 0 + weights 1 + weights 2 + weights 3 = 1 :=
      (sumFour weights).symm.trans located.barycentric.total
    rw [third, ← total]
    ring1
  · change normalize box point order.third - normalize box point order.second = weights 1
    rw [third, second]
    ring1
  · change normalize box point order.second - normalize box point order.first = weights 2
    rw [second, first]
    ring1
  · exact first

/-- The four original tests characterize membership in the specified original tetrahedron. -/
public theorem tetrahedronWeights_nonnegative_iff (box : Box) (proper : box.Proper) (index : Fin 6)
    (point : Fin 3 → Rational) :
    (∀ slot, 0 ≤ box.tetrahedronWeights index point slot) ↔
      Nonempty { located : box.TetrahedronLocation point // located.index = index } := by
  constructor
  · exact fun passes => ⟨box.locateTetrahedronAt proper index point passes⟩
  · intro ⟨located⟩ slot
    rw [← located.property, box.tetrahedronWeights_of_location proper located.val slot]
    exact located.val.barycentric.nonnegative slot

/-- The signed basis determinant is the original product of widths with the sign of its corner path. -/
public theorem tetrahedron_orientationDeterminant (box : Box) (index : Fin 6) :
    let width := fun axis => (box.axis axis).upper - (box.axis axis).lower
    let volume := width 0 * width 1 * width 2
    Tetrahedron.orientationDeterminant (box.tetrahedronVertices index) =
      if index = 1 ∨ index = 2 ∨ index = 5 then volume else -volume := by
  let x₀ := (box.axis 0).lower
  let y₀ := (box.axis 1).lower
  let z₀ := (box.axis 2).lower
  let x₁ := (box.axis 0).upper
  let y₁ := (box.axis 1).upper
  let z₁ := (box.axis 2).upper
  let origin : Vector3 Rational := ⟨x₀, y₀, z₀⟩
  let x : Vector3 Rational := ⟨x₁, y₀, z₀⟩
  let y : Vector3 Rational := ⟨x₀, y₁, z₀⟩
  let z : Vector3 Rational := ⟨x₀, y₀, z₁⟩
  let xy : Vector3 Rational := ⟨x₁, y₁, z₀⟩
  let xz : Vector3 Rational := ⟨x₁, y₀, z₁⟩
  let yz : Vector3 Rational := ⟨x₀, y₁, z₁⟩
  let opposite : Vector3 Rational := ⟨x₁, y₁, z₁⟩
  let volume := (x₁ - x₀) * (y₁ - y₀) * (z₁ - z₀)
  have paths : ∀ path : Fin 6, path = 0 ∨ path = 1 ∨ path = 2 ∨ path = 3 ∨ path = 4 ∨ path = 5 :=
    by decide +kernel
  rcases paths index with rfl | rfl | rfl | rfl | rfl | rfl
  · change Tetrahedron.referenceDeterminant origin z yz opposite = -volume
    unfold Tetrahedron.referenceDeterminant Vector3.determinant Vector3.displacement
    dsimp only [origin, z, yz, opposite, volume]
    ring1
  · change Tetrahedron.referenceDeterminant origin y yz opposite = volume
    unfold Tetrahedron.referenceDeterminant Vector3.determinant Vector3.displacement
    dsimp only [origin, y, yz, opposite, volume]
    ring1
  · change Tetrahedron.referenceDeterminant origin z xz opposite = volume
    unfold Tetrahedron.referenceDeterminant Vector3.determinant Vector3.displacement
    dsimp only [origin, z, xz, opposite, volume]
    ring1
  · change Tetrahedron.referenceDeterminant origin x xz opposite = -volume
    unfold Tetrahedron.referenceDeterminant Vector3.determinant Vector3.displacement
    dsimp only [origin, x, xz, opposite, volume]
    ring1
  · change Tetrahedron.referenceDeterminant origin y xy opposite = -volume
    unfold Tetrahedron.referenceDeterminant Vector3.determinant Vector3.displacement
    dsimp only [origin, y, xy, opposite, volume]
    ring1
  · change Tetrahedron.referenceDeterminant origin x xy opposite = volume
    unfold Tetrahedron.referenceDeterminant Vector3.determinant Vector3.displacement
    dsimp only [origin, x, xy, opposite, volume]
    ring1

/-- Every original tetrahedron of a proper box has nonzero orientation determinant. -/
public theorem tetrahedron_orientationDeterminant_ne_zero (box : Box) (proper : box.Proper) (index : Fin 6) :
    Tetrahedron.orientationDeterminant (box.tetrahedronVertices index) ≠ 0 := by
  rewrite [box.tetrahedron_orientationDeterminant index]
  dsimp only
  have width (axis : Fin 3) : 0 < (box.axis axis).upper - (box.axis axis).lower :=
    Arithmetic.sub_pos_direct (proper axis)
  have volume := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (width 0) (width 1)) (width 2)
  split
  · exact volume.ne'
  · have negative := Arithmetic.neg_lt_neg_direct volume
    rewrite [neg_zero] at negative
    exact negative.ne

end Purelib.Geometry.Space.Box
