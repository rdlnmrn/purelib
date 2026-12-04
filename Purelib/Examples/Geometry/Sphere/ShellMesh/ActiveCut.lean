module

public import Purelib.Geometry.Space.Tetrahedron.Slice
public import Purelib.Geometry.Space.Sphere.Implicit
public import Purelib.Data.Rat.Interval.Bisection.Bracket
public import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Width
import Purelib.Tactic.Ring

/-! # The latitude cut through one original spherical section triangle

The cut meets the staircase tetrahedron which first raises the first axis,
then the second, then the third. Its portion in the cut plane is a triangle.
Each ray from its single negative corner to the opposite edge has one
strictly ordered crossing of the original sphere polynomial.
-/

namespace Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The selected exact first-axis cut of the original sphere partition. -/
@[expose] public def coordinate : Rational := -5 / 8

/-- The actual spherical shell leaf crossed by the displayed latitude. -/
@[expose] public def leaf : Box :=
  ⟨Fin.cases ⟨-3, -1 / 2, by decide +kernel⟩
    (Fin.cases ⟨1 / 2, 3, by decide +kernel⟩ (fun _ => ⟨-1 / 2, 1 / 2, by decide +kernel⟩))⟩

/-- The original coordinate order whose first physical step raises the cut axis. -/
@[expose] public def tetrahedron : Fin 6 := 5

/-- The closed original radial clock interval of the cut triangle. -/
private def unit : Bounds := ⟨0, 1, by decide +kernel⟩

/-- The actual rational ambient point on the selected cut at two radial parameters. -/
@[expose] public def point (edge time : Rational) : Vector3 Rational :=
  ⟨coordinate, 1 / 2 + (19 / 8) * time, -1 / 2 + (19 / 20) * edge * time⟩

/-- The same cut segment in the original sphere polynomial's three coordinates. -/
@[expose] public def ray (edge time : Rational) : Fin 3 → Rational := Sphere.environment (point edge time)

/-- The same original cut coordinate is read at every actual radial parameter. -/
public theorem ray_cut (edge time : Rational) : ray edge time 0 = coordinate := by
  rfl

/-- Every original cut ray is the affine unit-clock segment between its own displayed endpoints. -/
public theorem ray_segment (edge time : Rational) (axis : Fin 3) :
    Box.segmentPoint (ray edge 0) (ray edge 1) time axis = ray edge time axis := by
  have choices : ∀ axis : Fin 3, axis = 0 ∨ axis = 1 ∨ axis = 2 := by decide +kernel
  rcases choices axis with rfl | rfl | rfl
  · change coordinate + (coordinate - coordinate) * time = coordinate
    ring1
  · change (1 / 2 + (19 / 8) * 0) + ((1 / 2 + (19 / 8) * 1) - (1 / 2 + (19 / 8) * 0)) * time = _
    change _ = 1 / 2 + (19 / 8) * time
    ring1
  · change (-1 / 2 + (19 / 20) * edge * 0) +
      ((-1 / 2 + (19 / 20) * edge * 1) - (-1 / 2 + (19 / 20) * edge * 0)) * time =
        -1 / 2 + (19 / 20) * edge * time
    ring1

/-- The exact original polynomial restriction along the selected cut ray. -/
@[expose] public def level (edge time : Rational) : Rational := Sphere.equation.eval (ray edge time)

/-- The linear clock coefficient for the original unit-sphere restriction. -/
private def linear (edge : Rational) : Rational := 19 / 8 - (19 / 20) * edge

/-- The quadratic clock coefficient is the quadrance of the original direction. -/
private def quadratic (edge : Rational) : Rational := (19 / 8 : Rational) ^ 2 + ((19 / 20) * edge) ^ 2

/-- The original ray level has its exact quadratic expression in the same clock. -/
private theorem level_eq (edge time : Rational) :
    level edge time = -7 / 64 + linear edge * time + quadratic edge * time ^ 2 := by
  unfold level
  rw [Sphere.equation_eval]
  change coordinate * coordinate + (1 / 2 + (19 / 8) * time) * (1 / 2 + (19 / 8) * time) +
    (-1 / 2 + (19 / 20) * edge * time) * (-1 / 2 + (19 / 20) * edge * time) - 1 = _
  let a : Rational := 19 / 8
  let b : Rational := (19 / 20) * edge
  have constant : coordinate * coordinate + (1 / 2 : Rational) * (1 / 2) + (-1 / 2) * (-1 / 2) - 1 = -7 / 64 := by
    decide +kernel
  have doubled : (1 / 2 : Rational) + 1 / 2 = 1 := by decide +kernel
  have negative : (-1 / 2 : Rational) + (-1 / 2) = -1 := by decide +kernel
  change coordinate * coordinate + (1 / 2 + a * time) * (1 / 2 + a * time) +
    (-1 / 2 + b * time) * (-1 / 2 + b * time) - 1 = _
  calc
    _ = (coordinate * coordinate + (1 / 2 : Rational) * (1 / 2) + (-1 / 2) * (-1 / 2) - 1) +
        (((1 / 2 : Rational) + 1 / 2) * a + ((-1 / 2 : Rational) + (-1 / 2)) * b) * time +
        (a ^ 2 + b ^ 2) * time ^ 2 := by ring1
    _ = _ := by
      rw [constant, doubled, negative]
      unfold linear quadratic
      dsimp only [a, b]
      ring1

/-- An upper bound on the opposite-edge parameter gives a lower bound on the linear coefficient. -/
private theorem linear_order {edge bound : Rational} (within : edge ≤ bound) :
    (19 / 8 : Rational) - (19 / 20) * bound ≤ linear edge := by
  unfold linear
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct within (by decide +kernel : 0 ≤ (19 / 20 : Rational))
  exact Arithmetic.sub_le_sub_left_direct upper (19 / 8)

/-- Every opposite-edge parameter in the original triangle has a positive lower bound. -/
private theorem linear_floor {edge : Rational} (within : edge ≤ 1) : (57 / 40 : Rational) ≤ linear edge :=
  (by decide +kernel : (57 / 40 : Rational) = 19 / 8 - (19 / 20) * 1).le.trans (linear_order within)

/-- The extension through the neighboring triangle retains a positive linear coefficient. -/
private theorem linear_floor_two {edge : Rational} (within : edge ≤ 2) : (19 / 40 : Rational) ≤ linear edge :=
  (by decide +kernel : (19 / 40 : Rational) = 19 / 8 - (19 / 20) * 2).le.trans (linear_order within)

/-- The quadratic coefficient of every original cut ray is nonnegative. -/
private theorem quadratic_nonnegative (edge : Rational) : 0 ≤ quadratic edge := by
  unfold quadratic
  have sum := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (19 / 8 : Rational))
    (Arithmetic.sq_nonneg_direct ((19 / 20) * edge))
  rw [zero_add] at sum
  exact sum

/-- The original cut apex has strict negative sphere level. -/
public theorem level_zero (edge : Rational) : level edge 0 = -7 / 64 := by
  rw [level_eq]
  ring1

/-- Every opposite-edge point of the original cut has strict positive sphere level. -/
public theorem opposite_positive {edge : Rational} (within : edge ≤ 1) : 0 < level edge 1 := by
  have first : 0 < (-7 / 64 : Rational) + linear edge :=
    (by decide +kernel : 0 < (-7 / 64 : Rational) + 57 / 40).trans_le
      (Arithmetic.add_le_add_direct (le_refl (-7 / 64 : Rational)) (linear_floor within))
  have last := Arithmetic.add_le_add_direct (le_rfl : (-7 / 64 : Rational) + linear edge ≤ _)
    (quadratic_nonnegative edge)
  rw [add_zero] at last
  have atOne : level edge 1 = -7 / 64 + linear edge + quadratic edge := by
    rw [level_eq]
    ring1
  exact first.trans_le (last.trans_eq atOne.symm)

/-- Differences of the retained level factor through the exact original clock increment. -/
private theorem level_difference (edge first last : Rational) : level edge last - level edge first =
    (last - first) * (linear edge + quadratic edge * (last + first)) := by
  rw [level_eq, level_eq]
  ring1

/-- The actual cut rays with opposite-edge parameter at most two have strictly increasing levels. -/
private theorem increasing_to_two {edge first last : Rational} (within : edge ≤ 2) (nonnegative : 0 ≤ first)
    (ordered : first < last) : level edge first < level edge last := by
  have linearPositive : 0 < linear edge :=
    (by decide +kernel : 0 < (19 / 40 : Rational)).trans_le (linear_floor_two within)
  have clocks := Arithmetic.add_le_add_direct (nonnegative.trans ordered.le) nonnegative
  rw [zero_add] at clocks
  have coefficient : 0 < linear edge + quadratic edge * (last + first) := by
    have rest := Arithmetic.mul_nonneg_direct (quadratic_nonnegative edge) clocks
    have extended := Arithmetic.add_le_add_direct (le_rfl : linear edge ≤ linear edge) rest
    rw [add_zero] at extended
    exact linearPositive.trans_le extended
  apply Arithmetic.lt_of_sub_pos_direct
  rw [level_difference]
  exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) coefficient

/-- The polynomial increases strictly along every actual original ray of the cut triangle. -/
public theorem level_increasing {edge first last : Rational} (within : edge ≤ 1) (nonnegative : 0 ≤ first)
    (ordered : first < last) : level edge first < level edge last :=
  increasing_to_two (within.trans (by decide +kernel)) nonnegative ordered

/-- The original ray has a retained strict sign crossing, refined without computing an irrational endpoint. -/
public def bracket (edge : Rational) (within : edge ≤ 1) : Bracket (level edge) 0 :=
  Bracket.ofInterval (level edge) 0 unit (by rw [show unit.lower = 0 from rfl, level_zero]; decide +kernel)
    (opposite_positive within).le

/-- The bracket retains the unmodified unit clock of the original radial segment. -/
public theorem bracket_endpoints (edge : Rational) (within : edge ≤ 1) :
    (bracket edge within).interval.lower = 0 ∧ (bracket edge within).interval.upper = 1 := by
  unfold bracket
  exact ⟨rfl, rfl⟩

/-- The original polynomial on the physical segment has the same retained radial level. -/
public theorem segmentLevel_eq (edge time : Rational) :
    Sphere.equation.eval (Box.segmentPoint (ray edge 0) (ray edge 1) time) = level edge time :=
  Sphere.equation.eval_congr _ _ (ray_segment edge time)

/-- The lower clock of a subbracket remains in the original unit interval. -/
private theorem lowerWithin {map : Rational → Rational} (first last : Bracket map 0)
    (within : last.interval.Refines first.interval) (ends : first.interval.lower = 0 ∧ first.interval.upper = 1) :
    0 ≤ last.interval.lower ∧ last.interval.lower ≤ 1 := by
  exact ⟨Eq.mp (congrArg (fun value => value ≤ last.interval.lower) ends.1) within.1,
    Eq.mp (congrArg (fun value => last.interval.lower ≤ value) ends.2)
      (last.interval.valid.trans within.2)⟩

/-- Refine the exact cut bracket and keep its lower clock in the original unit domain. -/
public def sample (edge : Rational) (within : edge ≤ 1) (depth : Nat) :
    { saved : Bracket (level edge) 0 // 0 ≤ saved.interval.lower ∧ saved.interval.lower ≤ 1 } :=
  let first := bracket edge within
  let last := Bracket.latest (first.refine depth)
  ⟨last, lowerWithin first last (first.refine_latest_refines depth) (bracket_endpoints edge within)⟩

/-- Every pair of exact rational zero clocks in the unit domain denotes the same crossing. -/
public theorem zero_unique {edge first last : Rational} (within : edge ≤ 1)
    (firstNonnegative : 0 ≤ first) (lastNonnegative : 0 ≤ last)
    (firstZero : level edge first = 0) (lastZero : level edge last = 0) : first = last := by
  apply Basic.le_antisymm
  · by_cases ordered : last < first
    · have impossible := level_increasing within lastNonnegative ordered
      rw [firstZero, lastZero] at impossible
      exact (impossible.2 le_rfl).elim
    · exact le_of_not_gt ordered
  · by_cases ordered : first < last
    · have impossible := level_increasing within firstNonnegative ordered
      rw [firstZero, lastZero] at impossible
      exact (impossible.2 le_rfl).elim
    · exact le_of_not_gt ordered

/-- The level read on the shortened ray shared by the original and adjacent cut arcs. -/
@[expose] public def halfLevel (edge clock : Rational) : Rational := level edge (clock / 2)

/-- The shortened rays retain a strictly increasing polynomial on the original clock. -/
public theorem halfLevel_increasing {edge first last : Rational} (edgeWithin : edge ≤ 2)
    (lower : 0 ≤ first) (ordered : first < last) : halfLevel edge first < halfLevel edge last := by
  have positive : (0 : Rational) < 2 := by decide +kernel
  have scaled : first / 2 < last / 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_lt_mul_of_pos_right_direct ordered (by decide +kernel)
  exact increasing_to_two edgeWithin (Field.div_nonneg_direct lower positive.le) scaled

/-- The shortened opposite edge has a strict positive level also on the adjacent arc. -/
private theorem halfLevel_last {edge : Rational} (edgeWithin : edge ≤ 2) : 0 < halfLevel edge 1 := by
  have atLast : halfLevel edge 1 = -7 / 64 + linear edge * (1 / 2) + quadratic edge * (1 / 2) ^ 2 :=
    level_eq edge (1 / 2)
  rw [atLast]
  have first : 0 < (-7 / 64 : Rational) + (19 / 40) * (1 / 2) := by decide +kernel
  have main := Arithmetic.add_le_add_direct (le_refl (-7 / 64 : Rational))
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (linear_floor_two edgeWithin)
      (by decide +kernel : 0 ≤ (1 / 2 : Rational)))
  have extended := Arithmetic.add_le_add_direct (le_refl ((-7 / 64 : Rational) + linear edge * (1 / 2)))
    (Arithmetic.mul_nonneg_direct (quadratic_nonnegative edge) (Arithmetic.sq_nonneg_direct (1 / 2 : Rational)))
  rw [add_zero] at extended
  exact (first.trans_le main).trans_le extended

/-- The exact shortened physical ray has its own signed bracket at each original edge parameter. -/
public def halfBracket (edge : Rational) (edgeWithin : edge ≤ 2) : Bracket (halfLevel edge) 0 :=
  Bracket.ofInterval (halfLevel edge) 0 unit (by
    change level edge (0 / 2) ≤ 0
    rw [show (0 / 2 : Rational) = 0 by decide +kernel, level_zero]
    decide +kernel) (halfLevel_last edgeWithin).le

/-- A single secant cap holds across all shorter rays in the two adjacent cut fans. -/
private theorem halfLevel_secant {edge first last : Rational} (edgeWithin : 0 ≤ edge ∧ edge ≤ 2)
    (firstNonnegative : 0 ≤ first) (lastWithin : last ≤ 1) (ordered : first ≤ last) :
    halfLevel edge last - halfLevel edge first ≤ 24 * (last - first) := by
  have positive : (0 : Rational) < 2 := by decide +kernel
  have firstBound := ordered.trans lastWithin
  have lastNonnegative := firstNonnegative.trans ordered
  have a : linear edge ≤ (3 : Rational) := by
    unfold linear
    have lower := Arithmetic.mul_nonneg_direct (by decide +kernel : 0 ≤ (19 / 20 : Rational)) edgeWithin.1
    have result := Arithmetic.sub_le_sub_left_direct lower (19 / 8)
    exact result.trans (by decide +kernel)
  have b : quadratic edge ≤ (10 : Rational) := by
    unfold quadratic
    have constant : 0 ≤ (19 / 20 : Rational) := by decide +kernel
    have ratio := Arithmetic.mul_le_mul_of_nonneg_left_direct edgeWithin.2 constant
    have square := Arithmetic.pow_le_pow_direct (Arithmetic.mul_nonneg_direct constant edgeWithin.1) ratio 2
    exact (Arithmetic.add_le_add_direct (le_refl ((19 / 8 : Rational) ^ 2)) square).trans (by decide +kernel)
  have clockUpper (time : Rational) (within : time ≤ 1) : time / 2 ≤ 1 :=
    (Field.div_le_iff_pos positive).2 (within.trans (by decide +kernel))
  have lastNonnegativeScaled := Field.div_nonneg_direct lastNonnegative positive.le
  have firstNonnegativeScaled := Field.div_nonneg_direct firstNonnegative positive.le
  have sumUpper := Arithmetic.add_le_add_direct (clockUpper last lastWithin) (clockUpper first firstBound)
  have sumNonnegative := Arithmetic.add_le_add_direct lastNonnegativeScaled firstNonnegativeScaled
  rw [zero_add] at sumNonnegative
  have product := Arithmetic.mul_le_mul_direct b sumUpper sumNonnegative (by decide +kernel)
  have rate : linear edge + quadratic edge * (last / 2 + first / 2) ≤ (24 : Rational) :=
    (Arithmetic.add_le_add_direct a product).trans (by decide +kernel)
  have gap : last / 2 - first / 2 ≤ last - first := by
    have nonnegative := Arithmetic.sub_nonneg_direct ordered
    have leOne : (1 / 2 : Rational) ≤ 1 := by decide +kernel
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct leOne nonnegative
    rw [mul_one] at scaled
    have equality : last / 2 - first / 2 = (last - first) * (1 / 2) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct]
      ring1
    exact equality.trans_le scaled
  have slopeNonnegative := Arithmetic.add_le_add_direct
    ((by decide +kernel : 0 ≤ (19 / 40 : Rational)).trans (linear_floor_two edgeWithin.2))
    (Arithmetic.mul_nonneg_direct (quadratic_nonnegative edge) sumNonnegative)
  rw [zero_add] at slopeNonnegative
  unfold halfLevel
  rw [level_difference]
  exact (Arithmetic.mul_le_mul_direct gap rate slopeNonnegative
    (Arithmetic.sub_nonneg_direct ordered)).trans_eq (mul_comm _ _)

/-- Compute a single retained sample of a shortened ray under any supplied positive residual margin.

The same signed bracket determines both its clock and actual evaluation.
A common scalar upper bound pays the residual after a computed finite number
of refinements for every original edge parameter in the two fans.
-/
public def halfSample (edge : Rational) (edgeWithin : 0 ≤ edge ∧ edge ≤ 2)
    (margin : Rational) (positive : 0 < margin) :
    { saved : Bracket (halfLevel edge) 0 //
      (0 ≤ saved.interval.lower ∧ saved.interval.lower ≤ 1) ∧
        Fraction.abs saved.lowerValue < margin } := by
  let first := halfBracket edge edgeWithin.2
  let request := (margin / 2) ^ 2
  let depth := first.sufficientDepth ((24 : Rational) ^ 2) request
  let saved := Bracket.latest (first.refine depth)
  have ends : first.interval.lower = 0 ∧ first.interval.upper = 1 := ⟨rfl, rfl⟩
  have narrower := first.refine_latest_refines depth
  have lower := lowerWithin first saved narrower ends
  have upper : saved.interval.upper ≤ 1 :=
    Eq.mp (congrArg (fun value => saved.interval.upper ≤ value) ends.2) narrower.2
  have gap := halfLevel_secant edgeWithin lower.1 upper saved.interval.valid
  have residual : Fraction.abs saved.lowerValue ≤ 24 * saved.interval.width := by
    have upperContains : 0 ≤ halfLevel edge saved.interval.upper := saved.upper_eq ▸ saved.above
    have negative : -halfLevel edge saved.interval.lower ≤
        halfLevel edge saved.interval.upper - halfLevel edge saved.interval.lower := by
      have bound := Arithmetic.add_le_add_right_direct upperContains (-halfLevel edge saved.interval.lower)
      rw [zero_add] at bound
      exact bound.trans_eq (by ring1)
    rw [Purelib.Data.Rat.Bounds.Abs.abs_of_nonpositive saved.below, saved.lower_eq]
    exact negative.trans gap
  have halfPositive : 0 < margin / 2 := Field.div_pos_direct positive (by decide +kernel)
  have paid := first.sufficientDepth_small ((24 : Rational) ^ 2) request (by decide +kernel)
    (Arithmetic.exact_rational_sq_pos halfPositive.ne')
  change (24 : Rational) ^ 2 * saved.interval.width ^ 2 ≤ (margin / 2) ^ 2 at paid
  have productSq : (24 : Rational) ^ 2 * saved.interval.width ^ 2 = (24 * saved.interval.width) ^ 2 := by
    ring1
  rw [productSq] at paid
  have small := (Arithmetic.nonnegative_le_of_sq_le_sq halfPositive.le paid).trans_lt
    (Field.half_lt_self positive)
  exact ⟨saved, lower, residual.trans_lt small⟩

end Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut
