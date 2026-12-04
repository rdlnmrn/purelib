module

public import Purelib.Algebra.FiniteSum.Rational.Order
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Fibers between complementary faces of a tetrahedron

A Boolean label at each vertex divides the tetrahedron into segments
between the two complementary faces. At a point with positive mass on
both faces, the endpoints are recovered by normalizing the two parts of
its barycentric coordinates.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

set_option genInjectivity false in
/-- The four nonnegative weights of a point in a closed tetrahedron. -/
public structure Barycentric where
  /-- The weights of the four original vertices. -/
  weight : Fin 4 → Rational
  /-- The weights are nonnegative, including on the boundary. -/
  nonnegative : ∀ index, 0 ≤ weight index
  /-- The weights sum to one. -/
  total : sumFin weight = 1

namespace Barycentric

/-- Evaluate an affine scalar reading on the four vertex values. -/
@[expose] public def affine (point : Barycentric) (values : Fin 4 → Rational) : Rational :=
  sumFin (fun index => point.weight index * values index)

/-- Evaluate the original spatial point at these barycentric coordinates. -/
@[expose] public def position (point : Barycentric) (vertices : Fin 4 → Vector3 Rational) :
    Vector3 Rational :=
  ⟨point.affine (fun index => (vertices index).t),
    point.affine (fun index => (vertices index).r),
    point.affine (fun index => (vertices index).s)⟩

/-- The original weight assigned to one of the two complementary faces. -/
@[expose] public def part (point : Barycentric) (labels : Fin 4 → Bool)
    (side : Bool) (index : Fin 4) : Rational :=
  if labels index = side then point.weight index else 0

/-- The total barycentric mass on one of the two complementary faces. -/
@[expose] public def mass (point : Barycentric) (labels : Fin 4 → Bool) (side : Bool) : Rational :=
  sumFin (point.part labels side)

/-- Each original weight is the sum of its two complementary parts. -/
theorem part_add (point : Barycentric) (labels : Fin 4 → Bool) (index : Fin 4) :
    point.part labels false index + point.part labels true index = point.weight index := by
  change (if labels index = false then point.weight index else 0) +
    (if labels index = true then point.weight index else 0) = point.weight index
  cases labels index
  · exact add_zero _
  · exact zero_add _

/-- Masking a zero weight leaves it zero on either complementary face. -/
theorem part_zero (point : Barycentric) (labels : Fin 4 → Bool) (side : Bool)
    (index : Fin 4) (zero : point.weight index = 0) : point.part labels side index = 0 := by
  change (if labels index = side then point.weight index else 0) = 0
  by_cases selected : labels index = side
  · rewrite [ite_eq_left selected]
    exact zero
  · exact ite_eq_right selected

/-- The two complementary face masses sum to one. -/
public theorem mass_add (point : Barycentric) (labels : Fin 4 → Bool) :
    point.mass labels false + point.mass labels true = 1 := by
  change sumFin (point.part labels false) + sumFin (point.part labels true) = 1
  rewrite [← sumFin_add]
  exact (sumFin_congr (point.part_add labels)).trans point.total

/-- A complementary face's barycentric mass is nonnegative. -/
public theorem mass_nonnegative (point : Barycentric) (labels : Fin 4 → Bool) (side : Bool) :
    0 ≤ point.mass labels side := by
  apply weight_sum_nonnegative
  intro index
  change 0 ≤ (if labels index = side then point.weight index else 0)
  by_cases onSide : labels index = side
  · rewrite [ite_eq_left onSide]
    exact point.nonnegative index
  · rewrite [ite_eq_right onSide]
    exact le_refl (0 : Rational)

/-- A point has positive mass on both complementary faces. -/
public abbrev Mixed (point : Barycentric) (labels : Fin 4 → Bool) : Prop :=
  0 < point.mass labels false ∧ 0 < point.mass labels true

/-- Divide the original part weights by their same positive mass. -/
def normalize (point : Barycentric) (labels : Fin 4 → Bool) (side : Bool)
    (positive : 0 < point.mass labels side) : Barycentric where
  weight index := point.part labels side index / point.mass labels side
  nonnegative index := Field.div_nonneg_direct
    (by
      change 0 ≤ (if labels index = side then point.weight index else 0)
      by_cases onSide : labels index = side
      · rewrite [ite_eq_left onSide]
        exact point.nonnegative index
      · rewrite [ite_eq_right onSide]
        exact le_refl (0 : Rational)) positive.le
  total := by
    change sumFin (fun index => point.part labels side index * (point.mass labels side)⁻¹) = 1
    rewrite [sumFin_mul_right]
    exact Fraction.Field.mul_inv_cancel _ positive.ne'

/-- Normalizing a side gives zero weight to every original vertex of the other side. -/
theorem normalize_off (point : Barycentric) (labels : Fin 4 → Bool) (side : Bool)
    (positive : 0 < point.mass labels side) (index : Fin 4) (off : labels index ≠ side) :
    (point.normalize labels side positive).weight index = 0 := by
  change (if labels index = side then point.weight index else 0) / point.mass labels side = 0
  rewrite [ite_eq_right off]
  exact Fraction.Field.zero_div_direct _

end Barycentric

set_option genInjectivity false in
/-- A segment with one endpoint on each of the two complementary faces. -/
public structure Fiber (labels : Fin 4 → Bool) where
  /-- The endpoint supported on the false-labeled face. -/
  first : Barycentric
  /-- The endpoint supported on the true-labeled face. -/
  last : Barycentric
  /-- True-labeled vertices have zero weight at the first endpoint. -/
  first_off : ∀ index, labels index = true → first.weight index = 0
  /-- False-labeled vertices have zero weight at the last endpoint. -/
  last_off : ∀ index, labels index = false → last.weight index = 0

namespace Barycentric

/-- Recover the two actual face endpoints through a mixed point. -/
public def fiber (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) : Fiber labels where
  first := point.normalize labels false mixed.1
  last := point.normalize labels true mixed.2
  first_off index onLast := point.normalize_off labels false mixed.1 index
    (fun onFirst => Bool.false_ne_true (onFirst.symm.trans onLast))
  last_off index onFirst := point.normalize_off labels true mixed.2 index
    (fun onLast => Bool.false_ne_true (onFirst.symm.trans onLast))

/-- The recovered endpoint weights read the original normalized false part. -/
public theorem fiber_first_weight (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (index : Fin 4) :
    (point.fiber labels mixed).first.weight index =
      point.part labels false index / point.mass labels false := (rfl)

/-- The recovered endpoint weights read the original normalized true part. -/
public theorem fiber_last_weight (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (index : Fin 4) :
    (point.fiber labels mixed).last.weight index =
      point.part labels true index / point.mass labels true := (rfl)

end Barycentric

namespace Fiber

variable {labels : Fin 4 → Bool}

/-- Read the given rational clock on the same closed segment. -/
public def atTime (fiber : Fiber labels) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : Barycentric where
  weight index := (1 - time) * fiber.first.weight index + time * fiber.last.weight index
  nonnegative index := by
    have both := Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct upper) (fiber.first.nonnegative index))
      (Arithmetic.mul_nonneg_direct lower (fiber.last.nonnegative index))
    rewrite [zero_add] at both
    exact both
  total := by
    rewrite [sumFin_add, sumFin_mul_left, sumFin_mul_left, fiber.first.total, fiber.last.total]
    ring1

/-- A segment clock uses the same affine combination at every original vertex. -/
public theorem atTime_weight (fiber : Fiber labels) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (index : Fin 4) :
    (fiber.atTime time lower upper).weight index =
      (1 - time) * fiber.first.weight index + time * fiber.last.weight index := (rfl)

/-- Affine readings on a fiber use the same affine clock as its original weights. -/
public theorem atTime_affine (fiber : Fiber labels) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (values : Fin 4 → Rational) :
    (fiber.atTime time lower upper).affine values =
      (1 - time) * fiber.first.affine values + time * fiber.last.affine values := by
  change sumFin (fun index => ((1 - time) * fiber.first.weight index +
    time * fiber.last.weight index) * values index) = _
  calc
    _ = sumFin (fun index => (1 - time) * (fiber.first.weight index * values index) +
        time * (fiber.last.weight index * values index)) :=
      sumFin_congr (fun _ => by ring1)
    _ = _ := by
      rewrite [sumFin_add, sumFin_mul_left, sumFin_mul_left]
      rfl

/-- Read the original segment in space using the same barycentric clock. -/
public theorem atTime_position (fiber : Fiber labels) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (vertices : Fin 4 → Vector3 Rational) :
    (fiber.atTime time lower upper).position vertices =
      Vector3.add (Vector3.scale (1 - time) (fiber.first.position vertices))
        (Vector3.scale time (fiber.last.position vertices)) := by
  apply Vector3.ext
  · exact fiber.atTime_affine time lower upper (fun index => (vertices index).t)
  · exact fiber.atTime_affine time lower upper (fun index => (vertices index).r)
  · exact fiber.atTime_affine time lower upper (fun index => (vertices index).s)

/-- The true-face mass of a fiber point recovers its clock. -/
public theorem atTime_mass (fiber : Fiber labels) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (fiber.atTime time lower upper).mass labels true = time := by
  calc
    _ = sumFin (fun index => time * fiber.last.weight index) := by
      apply sumFin_congr
      intro index
      cases label : labels index
      · change (if labels index = true then _ else 0) = _
        rewrite [ite_eq_right (fun impossible => Bool.false_ne_true (label.symm.trans impossible)),
          fiber.last_off index label]
        ring1
      · change (if labels index = true then _ else 0) = _
        rewrite [ite_eq_left label, atTime_weight, fiber.first_off index label]
        ring1
    _ = time := by
      rewrite [sumFin_mul_left, fiber.last.total]
      ring1

end Fiber

namespace Barycentric

/-- Positive mass on both complementary faces gives an interior fiber clock. -/
public theorem Mixed.clock_lt_one {point : Barycentric} {labels : Fin 4 → Bool}
    (mixed : point.Mixed labels) : point.mass labels true < 1 := by
  have first : point.mass labels false = 1 - point.mass labels true := by
    have sum := point.mass_add labels
    calc
      _ = point.mass labels false + point.mass labels true - point.mass labels true := by ring1
      _ = _ := congrArg (fun value : Rational => value - point.mass labels true) sum
  exact Arithmetic.lt_of_sub_pos_direct (first ▸ mixed.1)

/-- Reading the recovered segment at the original true mass recovers each original weight. -/
public theorem fiber_atTime_weight (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (index : Fin 4) :
    ((point.fiber labels mixed).atTime (point.mass labels true) mixed.2.le mixed.clock_lt_one.le).weight
      index = point.weight index := by
  have first : 1 - point.mass labels true = point.mass labels false := by
    calc
      _ = (point.mass labels false + point.mass labels true) - point.mass labels true :=
        congrArg (fun value : Rational => value - point.mass labels true) (point.mass_add labels).symm
      _ = _ := by ring1
  rewrite [Fiber.atTime_weight, first, fiber_first_weight, fiber_last_weight]
  calc
    _ = (point.part labels false index / point.mass labels false) * point.mass labels false +
        (point.part labels true index / point.mass labels true) * point.mass labels true := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ mixed.1.ne',
        Fraction.Field.div_mul_cancel_of_ne _ _ mixed.2.ne']
      exact point.part_add labels index

end Barycentric

namespace Fiber

variable {labels : Fin 4 → Bool}

/-- The false-face mass of a fiber point is the complement of its clock. -/
public theorem atTime_mass_first (fiber : Fiber labels) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (fiber.atTime time lower upper).mass labels false = 1 - time := by
  let point := fiber.atTime time lower upper
  have last := fiber.atTime_mass time lower upper
  have total := point.mass_add labels
  rewrite [last] at total
  calc
    _ = (point.mass labels false + time) - time := by ring1
    _ = _ := congrArg (fun value : Rational => value - time) total

/-- The interior of the segment has positive mass on both complementary faces. -/
public theorem atTime_mixed (fiber : Fiber labels) {time : Rational}
    (positive : 0 < time) (below : time < 1) :
    (fiber.atTime time positive.le below.le).Mixed labels :=
  ⟨(fiber.atTime_mass_first time positive.le below.le).symm ▸ Arithmetic.sub_pos_direct below,
    (fiber.atTime_mass time positive.le below.le).symm ▸ positive⟩

/-- Dividing a scaled coordinate by its original nonzero scale recovers it. -/
private theorem recover_scale (scale coordinate : Rational) (nonzero : scale ≠ 0) :
    (scale * coordinate) / scale = coordinate := by
  apply Fraction.Field.mul_right_cancel_of_ne (c := scale) nonzero
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  exact mul_comm _ _

/-- Normalizing any interior point of a segment recovers both original endpoint weights. -/
public theorem atTime_fiber_weight (fiber : Fiber labels) {time : Rational}
    (positive : 0 < time) (below : time < 1) (index : Fin 4) :
    let point := fiber.atTime time positive.le below.le
    let recovered := point.fiber labels (fiber.atTime_mixed positive below)
    recovered.first.weight index = fiber.first.weight index ∧
      recovered.last.weight index = fiber.last.weight index := by
  dsimp only
  constructor
  · rewrite [Barycentric.fiber_first_weight, atTime_mass_first]
    change (if labels index = false then _ else 0) / (1 - time) = _
    cases label : labels index
    · change (fiber.atTime time positive.le below.le).weight index / (1 - time) = _
      rewrite [atTime_weight, fiber.last_off index label, mul_zero, add_zero]
      exact recover_scale _ _ (Arithmetic.sub_pos_direct below).ne'
    · change (0 : Rational) / (1 - time) = _
      exact (Fraction.Field.zero_div_direct _).trans (fiber.first_off index label).symm
  · rewrite [Barycentric.fiber_last_weight, atTime_mass]
    change (if labels index = true then _ else 0) / time = _
    cases label : labels index
    · change (0 : Rational) / time = _
      exact (Fraction.Field.zero_div_direct _).trans (fiber.last_off index label).symm
    · change (fiber.atTime time positive.le below.le).weight index / time = _
      rewrite [atTime_weight, fiber.first_off index label, mul_zero, zero_add]
      exact recover_scale _ _ positive.ne'

/-- The unique interior clock at which the affine interpolant crosses zero. -/
@[expose] public def affineZero (fiber : Fiber labels) (values : Fin 4 → Rational) : Rational :=
  -(fiber.first.affine values) / (fiber.last.affine values - fiber.first.affine values)

/-- Opposite endpoint signs place the affine crossing strictly inside the original segment. -/
public theorem affineZero_inside (fiber : Fiber labels) (values : Fin 4 → Rational)
    (negative : fiber.first.affine values < 0) (positive : 0 < fiber.last.affine values) :
    0 < fiber.affineZero values ∧ fiber.affineZero values < 1 := by
  let first := fiber.first.affine values
  let last := fiber.last.affine values
  have gap : 0 < last - first := Arithmetic.sub_pos_direct (negative.trans positive)
  have negFirst : 0 < -first := by
    have ordered := Arithmetic.neg_lt_neg_direct negative
    rewrite [neg_zero] at ordered
    exact ordered
  change 0 < -first / (last - first) ∧ -first / (last - first) < 1
  refine ⟨Field.div_pos_direct negFirst gap, (Field.div_lt_iff_pos gap).mpr ?_⟩
  calc
    -first < last + -first := by
      have ordered := Arithmetic.add_lt_add_right_direct positive (-first)
      rewrite [zero_add] at ordered
      exact ordered
    _ = 1 * (last - first) := by ring1

/-- The affine interpolant vanishes at the retained crossing. -/
public theorem affineZero_eval (fiber : Fiber labels) (values : Fin 4 → Rational)
    (negative : fiber.first.affine values < 0) (positive : 0 < fiber.last.affine values) :
    let time := fiber.affineZero values
    let inside := fiber.affineZero_inside values negative positive
    (fiber.atTime time inside.1.le inside.2.le).affine values = 0 := by
  dsimp only
  rewrite [atTime_affine]
  let first := fiber.first.affine values
  let last := fiber.last.affine values
  have gap : 0 < last - first := Arithmetic.sub_pos_direct (negative.trans positive)
  change (1 - -first / (last - first)) * first + (-first / (last - first)) * last = 0
  calc
    _ = first + (-first / (last - first)) * (last - first) := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ gap.ne']
      ring1

/-- A zero of the affine interpolant on the original segment has the retained crossing clock. -/
public theorem affineZero_unique (fiber : Fiber labels) (values : Fin 4 → Rational)
    (negative : fiber.first.affine values < 0) (positive : 0 < fiber.last.affine values)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (zero : (fiber.atTime time lower upper).affine values = 0) :
    time = fiber.affineZero values := by
  let first := fiber.first.affine values
  let last := fiber.last.affine values
  have gap : 0 < last - first := Arithmetic.sub_pos_direct (negative.trans positive)
  rewrite [atTime_affine] at zero
  apply Fraction.Field.mul_right_cancel_of_ne (c := last - first) gap.ne'
  change time * (last - first) = (-first / (last - first)) * (last - first)
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ gap.ne']
  calc
    _ = ((1 - time) * first + time * last) - first := by ring1
    _ = 0 - first := congrArg (fun value : Rational => value - first) zero
    _ = _ := by ring1

end Fiber

namespace Barycentric

/-- A rational finite sum is unchanged by a certified bijection of its original indices. -/
private theorem sum_reindex (order : Bijection 4 4) (values : Fin 4 → Rational) :
    sumFin (fun index => values (order.forward index)) = sumFin values := by
  let entries := fun first last => if last = order.forward first then values last else 0
  calc
    _ = sumFin (fun first => sumFin (entries first)) := by
      exact sumFin_congr (fun first => (sumFin_ite_eq (order.forward first) values).symm)
    _ = sumFin (fun last => sumFin (fun first => entries first last)) := sumFin_swap entries
    _ = _ := by
      apply sumFin_congr
      intro last
      calc
        _ = sumFin (fun first => if first = order.backward last then values last else 0) := by
          apply sumFin_congr
          intro first
          by_cases selected : first = order.backward last
          · rewrite [ite_eq_left selected]
            change (if last = order.forward first then values last else 0) = _
            rewrite [selected, order.forward_backward, ite_eq_left rfl]
            rfl
          · rewrite [ite_eq_right selected]
            change (if last = order.forward first then values last else 0) = _
            apply ite_eq_right
            intro same
            exact selected ((order.backward_forward first).symm.trans (congrArg order.backward same.symm))
        _ = values last := sumFin_ite_eq (order.backward last) (fun _ => values last)

/-- The original signed part agrees in both coordinate orders when all supported labels agree. -/
private theorem part_reindex {left right : Barycentric} {leftLabels rightLabels : Fin 4 → Bool}
    (order : Bijection 4 4) (weights : ∀ index, left.weight index = right.weight (order.forward index))
    (labels : ∀ index, left.weight index ≠ 0 → leftLabels index = rightLabels (order.forward index))
    (side : Bool) (index : Fin 4) :
    left.part leftLabels side index = right.part rightLabels side (order.forward index) := by
  by_cases zero : left.weight index = 0
  · exact (left.part_zero leftLabels side index zero).trans
      (right.part_zero rightLabels side (order.forward index) ((weights index).symm.trans zero)).symm
  · change (if leftLabels index = side then left.weight index else 0) =
      (if rightLabels (order.forward index) = side then right.weight (order.forward index) else 0)
    rewrite [labels index zero, weights index]
    rfl

/-- The normalized face reading is independent of the incident tetrahedron's omitted vertices.

The index bijection may pair different unused vertices. The weights must
agree under that order, while only their supported labels and values have
to agree. Both original normalized endpoints are retained in the result.
-/
public theorem fiber_affine_agrees {left right : Barycentric} {leftLabels rightLabels : Fin 4 → Bool}
    (order : Bijection 4 4) (weights : ∀ index, left.weight index = right.weight (order.forward index))
    (labels : ∀ index, left.weight index ≠ 0 → leftLabels index = rightLabels (order.forward index))
    (leftMixed : left.Mixed leftLabels) (rightMixed : right.Mixed rightLabels)
    (leftValues rightValues : Fin 4 → Rational)
    (values : ∀ index, left.weight index ≠ 0 → leftValues index = rightValues (order.forward index)) :
    (left.fiber leftLabels leftMixed).first.affine leftValues =
      (right.fiber rightLabels rightMixed).first.affine rightValues ∧
    (left.fiber leftLabels leftMixed).last.affine leftValues =
      (right.fiber rightLabels rightMixed).last.affine rightValues := by
  have part := part_reindex order weights labels
  have mass (side : Bool) : left.mass leftLabels side = right.mass rightLabels side := by
    exact (sumFin_congr (part side)).trans (sum_reindex order (right.part rightLabels side))
  have affine (side : Bool) :
      sumFin (fun index => (left.part leftLabels side index / left.mass leftLabels side) * leftValues index) =
      sumFin (fun index => (right.part rightLabels side index / right.mass rightLabels side) * rightValues index) := by
    refine (sumFin_congr ?_).trans (sum_reindex order
      (fun index => (right.part rightLabels side index / right.mass rightLabels side) * rightValues index))
    intro index
    rewrite [part side index, mass side]
    by_cases zero : left.weight index = 0
    · have rightZero := (weights index).symm.trans zero
      rewrite [right.part_zero rightLabels side (order.forward index) rightZero,
        Fraction.Field.zero_div_direct, zero_mul, zero_mul]
      rfl
    · rewrite [values index zero]
      rfl
  exact ⟨affine false, affine true⟩

/-- Both physical fiber endpoints agree along the same shared face.

The two cells may order their vertices differently and have different
vertices outside the face. The original nonzero barycentric weights pair
only identical spatial vertices and their same labels.
-/
public theorem fiber_position_agrees {left right : Barycentric}
    {leftLabels rightLabels : Fin 4 → Bool}
    (order : Bijection 4 4) (weights : ∀ index, left.weight index = right.weight (order.forward index))
    (labels : ∀ index, left.weight index ≠ 0 → leftLabels index = rightLabels (order.forward index))
    (leftMixed : left.Mixed leftLabels) (rightMixed : right.Mixed rightLabels)
    (leftVertices rightVertices : Fin 4 → Vector3 Rational)
    (vertices : ∀ index, left.weight index ≠ 0 → leftVertices index = rightVertices (order.forward index)) :
    (left.fiber leftLabels leftMixed).first.position leftVertices =
      (right.fiber rightLabels rightMixed).first.position rightVertices ∧
    (left.fiber leftLabels leftMixed).last.position leftVertices =
      (right.fiber rightLabels rightMixed).last.position rightVertices := by
  have compare (coordinate : Vector3 Rational → Rational) :=
    fiber_affine_agrees order weights labels leftMixed rightMixed
      (fun index => coordinate (leftVertices index)) (fun index => coordinate (rightVertices index))
      (fun index active => congrArg coordinate (vertices index active))
  exact ⟨Vector3.ext (compare Vector3.t).1 (compare Vector3.r).1 (compare Vector3.s).1,
    Vector3.ext (compare Vector3.t).2 (compare Vector3.r).2 (compare Vector3.s).2⟩

end Barycentric

end Purelib.Geometry.Space.Tetrahedron
