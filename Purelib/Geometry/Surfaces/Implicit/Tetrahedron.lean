module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Bracket
public import Purelib.Data.Rat.Interval.Bisection.Bracket.Residual
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Correspondence of implicit and linear tetrahedral sections

Strict signs on both complementary faces exclude original zeros there.
Each remaining zero has a mixed fiber, with an exact zero of the vertex
interpolant on that same fiber. Conversely, complementary face signs
provide signed crossing brackets on the original level function along
every mixed fiber.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum weight_sum_nonnegative)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space.Tetrahedron (Barycentric Fiber)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

set_option genInjectivity false in
/-- Strict signs of the original level function on the two complementary tetrahedral faces.

The faces use the original vertices and their complete rational
barycentric coordinates. The inequalities concern the original level
function on each face, including every face edge and vertex.
-/
public structure FaceSigns (vertices : Fin 4 → Vector3 Rational)
    (labels : Fin 4 → Bool) (level : Vector3 Rational → Rational) : Prop where
  /-- The level function is negative on the whole false-labeled face. -/
  negative : ∀ point : Barycentric, (∀ index, labels index = true → point.weight index = 0) →
    level (point.position vertices) < 0
  /-- The level function is positive on the whole true-labeled face. -/
  positive : ∀ point : Barycentric, (∀ index, labels index = false → point.weight index = 0) →
    0 < level (point.position vertices)

namespace FaceSigns

variable {vertices : Fin 4 → Vector3 Rational} {labels : Fin 4 → Bool}
  {level : Vector3 Rational → Rational}

/-- Zero mass on a face forces all the original weights on that face to vanish. -/
private theorem weight_zero_of_mass_zero (point : Barycentric) (side : Bool)
    (zero : point.mass labels side = 0) (index : Fin 4) (selected : labels index = side) :
    point.weight index = 0 := by
  have nonnegative (entry : Fin 4) : 0 ≤ point.part labels side entry := by
    change 0 ≤ (if labels entry = side then point.weight entry else 0)
    by_cases onSide : labels entry = side
    · rewrite [ite_eq_left onSide]
      exact point.nonnegative entry
    · rewrite [ite_eq_right onSide]
      exact Basic.le_refl _
  have bounded := weight_le_sum (point.part labels side) nonnegative index
  change (if labels index = side then point.weight index else 0) ≤ point.mass labels side at bounded
  rewrite [ite_eq_left selected, zero] at bounded
  exact Basic.le_antisymm _ _ bounded (point.nonnegative index)

/-- Excluding support on either complementary face gives positive mass on both. -/
public theorem mixed_of_face_exclusion (point : Barycentric)
    (notFirst : ¬ (∀ index, labels index = true → point.weight index = 0))
    (notLast : ¬ (∀ index, labels index = false → point.weight index = 0)) : point.Mixed labels := by
  constructor
  · refine ⟨point.mass_nonnegative labels false, fun bounded => ?_⟩
    have massZero := Basic.le_antisymm _ _ bounded (point.mass_nonnegative labels false)
    exact notLast (weight_zero_of_mass_zero point false massZero)
  · refine ⟨point.mass_nonnegative labels true, fun bounded => ?_⟩
    have massZero := Basic.le_antisymm _ _ bounded (point.mass_nonnegative labels true)
    exact notFirst (weight_zero_of_mass_zero point true massZero)

/-- A zero of the original function has positive mass on both complementary faces. -/
public theorem mixed_of_zero (signs : FaceSigns vertices labels level) (point : Barycentric)
    (zero : level (point.position vertices) = 0) : point.Mixed labels := by
  apply mixed_of_face_exclusion point
  · intro support
    have negative := signs.negative point support
    rewrite [zero] at negative
    exact negative.2 (Basic.le_refl _)
  · intro support
    have positive := signs.positive point support
    rewrite [zero] at positive
    exact positive.2 (Basic.le_refl _)

/-- The affine image of an original vertex is the original vertex. -/
private theorem vertex_position (index : Fin 4) :
    (Barycentric.vertex index).position vertices = vertices index :=
  Vector3.ext (Barycentric.vertex_affine index (fun point => (vertices point).t))
    (Barycentric.vertex_affine index (fun point => (vertices point).r))
    (Barycentric.vertex_affine index (fun point => (vertices point).s))

/-- A vertex on the false face has negative original value. -/
public theorem vertex_negative (signs : FaceSigns vertices labels level) (index : Fin 4)
    (label : labels index = false) : level (vertices index) < 0 := by
  have reading := signs.negative (Barycentric.vertex index) (fun other onOther => by
    rewrite [Barycentric.vertex_weight]
    apply ite_eq_right
    intro equal
    exact Bool.false_ne_true (label.symm.trans ((congrArg labels equal).symm.trans onOther)))
  rewrite [vertex_position] at reading
  exact reading

/-- A vertex on the true face has positive original value. -/
public theorem vertex_positive (signs : FaceSigns vertices labels level) (index : Fin 4)
    (label : labels index = true) : 0 < level (vertices index) := by
  have reading := signs.positive (Barycentric.vertex index) (fun other onOther => by
    rewrite [Barycentric.vertex_weight]
    apply ite_eq_right
    intro equal
    exact Bool.false_ne_true (onOther.symm.trans ((congrArg labels equal).trans label)))
  rewrite [vertex_position] at reading
  exact reading

/-- At least one of the original barycentric weights is strictly positive. -/
private theorem has_positive_weight (point : Barycentric) : ∃ index, 0 < point.weight index := by
  cases Purelib.Data.Fin.Check.check (fun index => point.weight index = 0) with
  | valid all =>
    have empty : sumFin point.weight = 0 := (sumFin_congr all).trans sumFin_zero
    exact False.elim ((show (1 : Rational) ≠ 0 by decide) (point.total.symm.trans empty))
  | invalid index nonzero =>
    exact ⟨index, ⟨point.nonnegative index, fun bounded =>
      nonzero (Basic.le_antisymm _ _ bounded (point.nonnegative index))⟩⟩

/-- An affine reading is positive if all original supported values are positive. -/
private theorem affine_positive (point : Barycentric) (values : Fin 4 → Rational)
    (positive : ∀ index, point.weight index ≠ 0 → 0 < values index) : 0 < point.affine values := by
  obtain ⟨index, weight⟩ := has_positive_weight point
  have termPositive := Arithmetic.mul_pos_direct weight (positive index weight.ne')
  have nonnegative (entry : Fin 4) : 0 ≤ point.weight entry * values entry := by
    by_cases inactive : point.weight entry = 0
    · rewrite [inactive, zero_mul]
      exact Basic.le_refl _
    · exact Arithmetic.mul_nonneg_direct (point.nonnegative entry) (positive entry inactive).le
  exact termPositive.trans_le (weight_le_sum (fun entry => point.weight entry * values entry) nonnegative index)

/-- An affine reading of pointwise negated values negates the original affine reading. -/
private theorem affine_neg (point : Barycentric) (values : Fin 4 → Rational) :
    point.affine (fun index => -values index) = -point.affine values := by
  change sumFin (fun index => point.weight index * -values index) = _
  calc
    _ = sumFin (fun index => -(point.weight index * values index)) :=
      sumFin_congr (fun _ => mul_neg _ _)
    _ = _ := sumFin_neg _

/-- On the whole false face, the affine interpolant has negative value. -/
private theorem affine_false (signs : FaceSigns vertices labels level) (point : Barycentric)
    (off : ∀ index, labels index = true → point.weight index = 0) :
    point.affine (fun index => level (vertices index)) < 0 := by
  have reading := affine_positive point (fun index => -level (vertices index)) (fun index active => by
    have onFalse : labels index = false := by
      cases label : labels index
      · rfl
      · exact False.elim (active (off index label))
    have negative := Arithmetic.neg_lt_neg_direct (signs.vertex_negative index onFalse)
    rewrite [neg_zero] at negative
    exact negative)
  rewrite [affine_neg] at reading
  have negative := Arithmetic.neg_lt_neg_direct reading
  rewrite [neg_neg, neg_zero] at negative
  exact negative

/-- On the whole true face, the affine interpolant has positive value. -/
private theorem affine_true (signs : FaceSigns vertices labels level) (point : Barycentric)
    (off : ∀ index, labels index = false → point.weight index = 0) :
    0 < point.affine (fun index => level (vertices index)) :=
  affine_positive point (fun index => level (vertices index)) (fun index active => by
    apply signs.vertex_positive
    cases label : labels index
    · exact False.elim (active (off index label))
    · rfl)

/-- The false endpoint of every mixed fiber has negative interpolated value. -/
public theorem affine_negative (signs : FaceSigns vertices labels level) (fiber : Fiber labels) :
    fiber.first.affine (fun index => level (vertices index)) < 0 :=
  signs.affine_false fiber.first fiber.first_off

/-- The true endpoint of every mixed fiber has positive interpolated value. -/
public theorem affine_positive_last (signs : FaceSigns vertices labels level) (fiber : Fiber labels) :
    0 < fiber.last.affine (fun index => level (vertices index)) :=
  signs.affine_true fiber.last fiber.last_off

/-- A zero of the interpolant has positive mass on both complementary faces. -/
public theorem mixed_of_linear_zero (signs : FaceSigns vertices labels level) (point : Barycentric)
    (zero : point.affine (fun index => level (vertices index)) = 0) : point.Mixed labels := by
  apply mixed_of_face_exclusion point
  · intro support
    have negative := signs.affine_false point support
    rewrite [zero] at negative
    exact negative.2 (Basic.le_refl _)
  · intro support
    have positive := signs.affine_true point support
    rewrite [zero] at positive
    exact positive.2 (Basic.le_refl _)

/-- Project a mixed point to the linear zero section using the retained original vertex readings. -/
public def linearPointFromReadings (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) (values : Fin 4 → Rational)
    (original : ∀ index, values index = level (vertices index)) :
    { image : Barycentric // image.Mixed labels ∧ image.affine values = 0 } :=
  let fiber := point.fiber labels mixed
  have readback (endpoint : Barycentric) :
      endpoint.affine values = endpoint.affine (fun index => level (vertices index)) := by
    unfold Barycentric.affine
    exact sumFin_congr (fun index => congrArg (fun value => endpoint.weight index * value) (original index))
  have negative : fiber.first.affine values < 0 := (readback fiber.first).symm ▸ signs.affine_negative fiber
  have positive : 0 < fiber.last.affine values := (readback fiber.last).symm ▸ signs.affine_positive_last fiber
  let time := fiber.affineZero values
  let inside := fiber.affineZero_inside values negative positive
  ⟨fiber.atTime time inside.1.le inside.2.le, fiber.atTime_mixed inside.1 inside.2,
    fiber.affineZero_eval values negative positive⟩

/-- The affine projection uses the exact zero clock of the retained vertex readings. -/
public theorem linearPointFromReadings_eq_atTime (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) (values : Fin 4 → Rational)
    (original : ∀ index, values index = level (vertices index)) :
    let fiber := point.fiber labels mixed
    have readback (endpoint : Barycentric) :
        endpoint.affine values = endpoint.affine (fun index => level (vertices index)) :=
      sumFin_congr (fun index => congrArg (fun value => endpoint.weight index * value) (original index))
    let inside := fiber.affineZero_inside values
      ((readback fiber.first).symm ▸ signs.affine_negative fiber)
      ((readback fiber.last).symm ▸ signs.affine_positive_last fiber)
    (signs.linearPointFromReadings point mixed values original).val =
      fiber.atTime (fiber.affineZero values) inside.1.le inside.2.le := (rfl)

/-- The linear projection reads the original physical fiber at its affine zero clock. -/
public theorem linearPointFromReadings_position (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) (values : Fin 4 → Rational)
    (original : ∀ index, values index = level (vertices index)) :
    let fiber := point.fiber labels mixed
    let time := fiber.affineZero values
    (signs.linearPointFromReadings point mixed values original).val.position vertices =
      Vector3.add (Vector3.scale (1 - time) (fiber.first.position vertices))
        (Vector3.scale time (fiber.last.position vertices)) := by
  let fiber := point.fiber labels mixed
  have readback (endpoint : Barycentric) :
      endpoint.affine values = endpoint.affine (fun index => level (vertices index)) :=
    sumFin_congr (fun index => congrArg (fun value => endpoint.weight index * value) (original index))
  have negative : fiber.first.affine values < 0 := (readback fiber.first).symm ▸ signs.affine_negative fiber
  have positive : 0 < fiber.last.affine values := (readback fiber.last).symm ▸ signs.affine_positive_last fiber
  have inside := fiber.affineZero_inside values negative positive
  exact fiber.atTime_position (fiber.affineZero values) inside.1.le inside.2.le vertices

/-- The projected linear point recovers the same two normalized endpoints of the original fiber. -/
public theorem linearPointFromReadings_fiber (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) (values : Fin 4 → Rational)
    (original : ∀ index, values index = level (vertices index)) (index : Fin 4) :
    let fiber := point.fiber labels mixed
    let image := signs.linearPointFromReadings point mixed values original
    let recovered := image.val.fiber labels image.property.1
    recovered.first.weight index = fiber.first.weight index ∧
      recovered.last.weight index = fiber.last.weight index := by
  let fiber := point.fiber labels mixed
  have readback (endpoint : Barycentric) :
      endpoint.affine values = endpoint.affine (fun index => level (vertices index)) :=
    sumFin_congr (fun index => congrArg (fun value => endpoint.weight index * value) (original index))
  have negative : fiber.first.affine values < 0 := (readback fiber.first).symm ▸ signs.affine_negative fiber
  have positive : 0 < fiber.last.affine values := (readback fiber.last).symm ▸ signs.affine_positive_last fiber
  have inside := fiber.affineZero_inside values negative positive
  exact fiber.atTime_fiber_weight inside.1 inside.2 index

/-- Project a mixed point to the linear zero section along its original fiber.

On input from the original zero set, `mixed_of_zero` derives the required
positive masses from the two strict face signs.
-/
public def linearPoint (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) :
    { image : Barycentric // image.Mixed labels ∧ image.affine (fun index => level (vertices index)) = 0 } :=
  signs.linearPointFromReadings point mixed (fun index => level (vertices index)) (fun _ => rfl)

/-- The linear section point lies on exactly the original mixed fiber. -/
public theorem linearPoint_fiber (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) (index : Fin 4) :
    let original := point.fiber labels mixed
    let projected := signs.linearPoint point mixed
    let recovered := projected.val.fiber labels projected.property.1
    recovered.first.weight index = original.first.weight index ∧
      recovered.last.weight index = original.last.weight index :=
  signs.linearPointFromReadings_fiber point mixed (fun slot => level (vertices slot)) (fun _ => rfl) index

/-- Projecting a zero of the interpolant recovers its original barycentric coordinates. -/
public theorem linearPoint_of_zero (signs : FaceSigns vertices labels level) (point : Barycentric)
    (zero : point.affine (fun index => level (vertices index)) = 0) (index : Fin 4) :
    (signs.linearPoint point (signs.mixed_of_linear_zero point zero)).val.weight index = point.weight index := by
  let mixed := signs.mixed_of_linear_zero point zero
  let fiber := point.fiber labels mixed
  let values := fun index => level (vertices index)
  let time := point.mass labels true
  have originalZero : (fiber.atTime time mixed.2.le mixed.clock_lt_one.le).affine values = 0 := by
    change sumFin (fun entry => (fiber.atTime time mixed.2.le mixed.clock_lt_one.le).weight entry *
      values entry) = 0
    calc
      _ = point.affine values := sumFin_congr (fun entry =>
        congrArg (fun weight : Rational => weight * values entry) (point.fiber_atTime_weight labels mixed entry))
      _ = _ := zero
  have clock := fiber.affineZero_unique values (signs.affine_negative fiber) (signs.affine_positive_last fiber)
    time mixed.2.le mixed.clock_lt_one.le originalZero
  have inside := fiber.affineZero_inside values (signs.affine_negative fiber) (signs.affine_positive_last fiber)
  change (fiber.atTime (fiber.affineZero values) inside.1.le inside.2.le).weight index = _
  rewrite [Fiber.atTime_weight, ← clock]
  calc
    _ = (fiber.atTime time mixed.2.le mixed.clock_lt_one.le).weight index :=
      (fiber.atTime_weight time mixed.2.le mixed.clock_lt_one.le index).symm
    _ = _ := point.fiber_atTime_weight labels mixed index

/-- Construct the original signed root bracket on the same mixed fiber. -/
public def crossing (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) :
    Bracket ((point.fiber labels mixed).restrict vertices level) 0 :=
  let fiber := point.fiber labels mixed
  fiber.bracket vertices level (signs.negative fiber.first fiber.first_off) (signs.positive fiber.last fiber.last_off)

/-- The signed crossing keeps the bracket initialized with those same original fiber endpoints. -/
public theorem crossing_eq (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) :
    let fiber := point.fiber labels mixed
    signs.crossing point mixed =
      fiber.bracket vertices level (signs.negative fiber.first fiber.first_off)
        (signs.positive fiber.last fiber.last_off) := (rfl)

/-- The two original signed crossings have identical finite data when their spatial endpoints agree. -/
public theorem crossing_agrees {otherVertices : Fin 4 → Vector3 Rational} {otherLabels : Fin 4 → Bool}
    (first : FaceSigns vertices labels level) (last : FaceSigns otherVertices otherLabels level)
    (left right : Barycentric) (leftMixed : left.Mixed labels) (rightMixed : right.Mixed otherLabels)
    (firstPosition : (left.fiber labels leftMixed).first.position vertices =
      (right.fiber otherLabels rightMixed).first.position otherVertices)
    (lastPosition : (left.fiber labels leftMixed).last.position vertices =
      (right.fiber otherLabels rightMixed).last.position otherVertices)
    (depth : Nat) :
    let leftSaved := Bracket.latest ((first.crossing left leftMixed).refine depth)
    let rightSaved := Bracket.latest ((last.crossing right rightMixed).refine depth)
    leftSaved.interval = rightSaved.interval ∧
      leftSaved.lowerValue = rightSaved.lowerValue ∧ leftSaved.upperValue = rightSaved.upperValue := by
  dsimp only
  rewrite [first.crossing_eq, last.crossing_eq]
  let leftFiber := left.fiber labels leftMixed
  let rightFiber := right.fiber otherLabels rightMixed
  exact leftFiber.bracket_agrees rightFiber vertices otherVertices level firstPosition lastPosition
    (first.negative leftFiber.first leftFiber.first_off) (first.positive leftFiber.last leftFiber.last_off)
    (last.negative rightFiber.first rightFiber.first_off) (last.positive rightFiber.last rightFiber.last_off) depth

/-- The original crossing starts from the full affine clock of this fiber. -/
public theorem crossing_interval (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) (time : Rational) :
    (signs.crossing point mixed).interval.Contains time ↔ 0 ≤ time ∧ time ≤ 1 := by
  rw [signs.crossing_eq]
  exact Fiber.bracket_contains _ _ time

/-- The mixed point's original clock and recovered fiber read back its original position. -/
public theorem original_position (point : Barycentric) (mixed : point.Mixed labels) :
    ((point.fiber labels mixed).atTime (point.mass labels true) mixed.2.le mixed.clock_lt_one.le).position vertices =
      point.position vertices := by
  have read (coordinate : Vector3 Rational → Rational) :=
    sumFin_congr (fun index => congrArg (fun weight : Rational => weight * coordinate (vertices index))
      (point.fiber_atTime_weight labels mixed index))
  exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- Every rational zero stays in the matching fiber's finite root brackets under a strict secant law. -/
public theorem crossing_contains (signs : FaceSigns vertices labels level) (point : Barycentric)
    (zero : level (point.position vertices) = 0)
    (strict : ∀ first last : Rational, 0 ≤ first → last ≤ 1 → first < last →
      let fiber := point.fiber labels (signs.mixed_of_zero point zero)
      fiber.restrict vertices level first < fiber.restrict vertices level last)
    (depth : Nat) :
    (Bracket.latest
      ((signs.crossing point (signs.mixed_of_zero point zero)).refine depth)).interval.Contains
        (point.mass labels true) := by
  let mixed := signs.mixed_of_zero point zero
  let fiber := point.fiber labels mixed
  have root : fiber.restrict vertices level (point.mass labels true) = 0 := by
    rewrite [fiber.restrict_atTime vertices level _ mixed.2.le mixed.clock_lt_one.le,
      original_position point mixed]
    exact zero
  exact fiber.bracket_refine_contains vertices level
    (signs.negative fiber.first fiber.first_off) (signs.positive fiber.last fiber.last_off)
    strict (point.mass labels true) mixed.2.le mixed.clock_lt_one.le root depth

/-- The original restriction at the sampled clock has a squared residual paid by its actual Lipschitz modulus. -/
public theorem clock_residual (signs : FaceSigns vertices labels level) (point : Barycentric)
    (mixed : point.Mixed labels) (slope : Rational)
    (modulus : let saved := signs.crossing point mixed
      ∀ first last, saved.interval.Contains first → saved.interval.Contains last →
        ((point.fiber labels mixed).restrict vertices level last -
          (point.fiber labels mixed).restrict vertices level first) ^ 2 ≤ slope * (last - first) ^ 2)
    (depth : Nat) :
    let saved := signs.crossing point mixed
    ((point.fiber labels mixed).restrict vertices level (Bracket.latest (saved.refine depth)).interval.lower) ^ 2 ≤
      slope * quarterRadius (saved.interval.width ^ 2) depth := by
  dsimp only
  have paid := (signs.crossing point mixed).clock_residual_sq slope modulus depth
  let saved := signs.crossing point mixed
  let value := (point.fiber labels mixed).restrict vertices level (Bracket.latest (saved.refine depth)).interval.lower
  have same : (0 - value) ^ 2 = value ^ 2 := by ring1
  change (0 - value) ^ 2 ≤ _ at paid
  rewrite [same] at paid
  exact paid

end FaceSigns

end Purelib.Geometry.Surfaces.Implicit
