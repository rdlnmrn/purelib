module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent
public import Purelib.Geometry.Space.Tetrahedron.Orientation
import Purelib.LinearAlgebra.Coordinates4.Determinant
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent.Stability
import Purelib.Tactic.Ring

/-! # Transport of an original fiber frame to an interior clock

At the original mixed point, variations are projected off the clock. At
another interior clock their two face parts are reweighted by positive
rational factors. An oriented determinant formed with the actual clock
direction stays nonzero throughout this transport.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3.Matrix (determinantThree)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.LinearAlgebra.Coordinates4.Determinant (determinantFour)

namespace Barycentric

/-- Realize a signed direction in the same original four spatial vertices. -/
public def directionPosition (change : Fin 4 → Rational) (vertices : Fin 4 → Vector3 Rational) : Vector3 Rational :=
  ⟨sumFin (fun index => change index * (vertices index).t),
    sumFin (fun index => change index * (vertices index).r),
    sumFin (fun index => change index * (vertices index).s)⟩

/-- Pointwise identical original directional weights realize the same spatial vector. -/
public theorem directionPosition_congr {first last : Fin 4 → Rational} (vertices : Fin 4 → Vector3 Rational)
    (same : ∀ index, first index = last index) :
    directionPosition first vertices = directionPosition last vertices := by
  have read (coordinate : Vector3 Rational → Rational) :
      sumFin (fun index => first index * coordinate (vertices index)) =
        sumFin (fun index => last index * coordinate (vertices index)) :=
    sumFin_congr (fun index => congrArg (fun weight : Rational => weight * coordinate (vertices index)) (same index))
  exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- The difference of two original weight arrays reads the difference of their affine values. -/
public theorem direction_affine_sub (first last : Barycentric) (values : Fin 4 → Rational) :
    sumFin (fun index => (last.weight index - first.weight index) * values index) =
      last.affine values - first.affine values := by
  change _ = sumFin (fun index => last.weight index * values index) -
    sumFin (fun index => first.weight index * values index)
  rw [← sumFin_sub]
  exact sumFin_congr (fun _ => sub_mul _ _ _)

/-- A difference of original weight arrays reads the corresponding spatial difference. -/
public theorem directionPosition_sub (first last : Barycentric) (vertices : Fin 4 → Vector3 Rational) :
    directionPosition (fun index => last.weight index - first.weight index) vertices =
      (last.position vertices).sub (first.position vertices) :=
  Vector3.ext (direction_affine_sub first last (fun index => (vertices index).t))
    (direction_affine_sub first last (fun index => (vertices index).r))
    (direction_affine_sub first last (fun index => (vertices index).s))

/-- The original weighted derivative realizes the same computed spatial tangent. -/
private theorem fiberTangent_eq_directionPosition (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (time : Rational) (change : Fin 4 → Rational)
    (vertices : Fin 4 → Vector3 Rational) :
    point.fiberTangent labels mixed time change vertices =
      directionPosition (point.fiberWeightSlope labels mixed time change) vertices := by
  rw [fiberTangent_coordinates]
  exact Vector3.ext (point.fiberSlope_eq_weights labels mixed time change (fun index => (vertices index).t))
    (point.fiberSlope_eq_weights labels mixed time change (fun index => (vertices index).r))
    (point.fiberSlope_eq_weights labels mixed time change (fun index => (vertices index).s))

/-- The original indexed weight arrays are the rows of a homogeneous determinant. -/
private def weightDet (base first second third : Fin 4 → Rational) : Rational :=
  determinantFour (base 0) (base 1) (base 2) (base 3)
    (first 0) (first 1) (first 2) (first 3)
    (second 0) (second 1) (second 2) (second 3)
    (third 0) (third 1) (third 2) (third 3)

/-- Replace the four original rows using their pointwise readbacks. -/
private theorem weightDet_congr {base first second third nextBase nextFirst nextSecond nextThird : Fin 4 → Rational}
    (base_eq : ∀ index, base index = nextBase index) (first_eq : ∀ index, first index = nextFirst index)
    (second_eq : ∀ index, second index = nextSecond index) (third_eq : ∀ index, third index = nextThird index) :
    weightDet base first second third = weightDet nextBase nextFirst nextSecond nextThird := by
  unfold weightDet
  rw [base_eq 0, base_eq 1, base_eq 2, base_eq 3, first_eq 0, first_eq 1, first_eq 2, first_eq 3,
    second_eq 0, second_eq 1, second_eq 2, second_eq 3, third_eq 0, third_eq 1, third_eq 2, third_eq 3]

/-- Reweighting each original vertex multiplies the homogeneous determinant by the four factors. -/
private theorem weightDet_diagonal (scale base first second third : Fin 4 → Rational) :
    weightDet (fun i => scale i * base i) (fun i => scale i * first i)
        (fun i => scale i * second i) (fun i => scale i * third i) =
      (scale 0 * scale 1 * scale 2 * scale 3) * weightDet base first second third := by
  unfold weightDet determinantFour
  simp only [determinantThree]
  ring1

/-- Subtracting clock multiples from the first two directions keeps the original determinant. -/
private theorem weightDet_project (base first second third : Fin 4 → Rational) (firstRate secondRate : Rational) :
    weightDet base (fun i => first i - firstRate * third i)
        (fun i => second i - secondRate * third i) third = weightDet base first second third := by
  unfold weightDet determinantFour
  simp only [determinantThree]
  ring1

/-- Adding the base to the scaled clock leaves only the clock's determinant factor. -/
private theorem weightDet_clock (base first second third : Fin 4 → Rational) (offset scale : Rational) :
    weightDet base first second (fun i => offset * base i + scale * third i) =
      scale * weightDet base first second third := by
  unfold weightDet determinantFour
  simp only [determinantThree]
  ring1

/-- The zero-index weight is determined by the total and the remaining three original indices. -/
private theorem first_weight (weights : Fin 4 → Rational) (total : Rational) (same : sumFin weights = total) :
    weights 0 = total - (weights 1 + weights 2 + weights 3) := by
  repeat rw [sumFin_succ] at same
  change weights 0 + (weights 1 + (weights 2 + (weights 3 + 0))) = total at same
  calc
    _ = (weights 0 + (weights 1 + (weights 2 + (weights 3 + 0)))) -
        (weights 1 + weights 2 + weights 3) := by ring1
    _ = _ := by rw [same]

/-- Read only the three non-reference entries of the specified weight direction. -/
private def reduced (weights : Fin 4 → Rational) : Vector3 Rational :=
  ⟨weights 1, weights 2, weights 3⟩

/-- Removing the reference column reduces the homogeneous determinant to the three direction rows. -/
private theorem weightDet_reduced (base : Barycentric) (first second third : Fin 4 → Rational)
    (firstTotal : sumFin first = 0) (secondTotal : sumFin second = 0) (thirdTotal : sumFin third = 0) :
    weightDet base.weight first second third =
      Vector3.determinant (reduced first) (reduced second) (reduced third) := by
  unfold weightDet determinantFour
  rw [first_weight base.weight 1 base.total, first_weight first 0 firstTotal,
    first_weight second 0 secondTotal, first_weight third 0 thirdTotal]
  simp only [determinantThree, reduced, Vector3.determinant]
  ring1

/-- Form a three-dimensional matrix using the three specified row vectors. -/
private def rows (first second third : Vector3 Rational) : Matrix3 Rational :=
  ⟨first.t, first.r, first.s, second.t, second.r, second.s, third.t, third.r, third.s⟩

/-- The actual tetrahedral basis, with differences from the original reference vertex as rows. -/
private def vertexBasis (vertices : Fin 4 → Vector3 Rational) : Matrix3 Rational :=
  rows ((vertices 1).sub (vertices 0)) ((vertices 2).sub (vertices 0)) ((vertices 3).sub (vertices 0))

/-- Restrict an original value bank to its differences from the reference vertex. -/
private def valueDifferences (values : Fin 4 → Rational) : Vector3 Rational :=
  ⟨values 1 - values 0, values 2 - values 0, values 3 - values 0⟩

/-- A zero-total weight direction pairs with the original differences from the reference vertex. -/
private theorem affineDirection_eq_reduced (change values : Fin 4 → Rational) (total : sumFin change = 0) :
    sumFin (fun index => change index * values index) = (reduced change).dot (valueDifferences values) := by
  repeat rw [sumFin_succ]
  change change 0 * values 0 + (change 1 * values 1 + (change 2 * values 2 + (change 3 * values 3 + 0))) =
    change 1 * (values 1 - values 0) + change 2 * (values 2 - values 0) + change 3 * (values 3 - values 0)
  rw [first_weight change 0 total]
  ring1

/-- A zero-total affine weight direction is a row vector in the original tetrahedral basis. -/
private theorem directionPosition_eq_basis (change : Fin 4 → Rational) (vertices : Fin 4 → Vector3 Rational)
    (total : sumFin change = 0) :
    directionPosition change vertices = (vertexBasis vertices).rowMul (reduced change) :=
  Vector3.ext (affineDirection_eq_reduced change (fun index => (vertices index).t) total)
    (affineDirection_eq_reduced change (fun index => (vertices index).r) total)
    (affineDirection_eq_reduced change (fun index => (vertices index).s) total)

/-- Test the area normal of two annihilated directions against the original transversal. -/
public theorem determinant_mul_covector (first second third normal : Vector3 Rational)
    (firstZero : first.dot normal = 0) (secondZero : second.dot normal = 0) :
    (first.cross second).scale (third.dot normal) =
      normal.scale (Vector3.determinant first second third) := by
  have expansion :
      (((first.cross second).scale (third.dot normal)).add
          ((second.cross third).scale (first.dot normal))).add ((third.cross first).scale (second.dot normal)) =
        normal.scale (Vector3.determinant first second third) := by
    apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.cross, Vector3.scale, Vector3.dot, Vector3.determinant] <;>
      ring1
  rw [firstZero, secondZero] at expansion
  apply Vector3.ext
  · have coordinate := congrArg Vector3.t expansion
    dsimp only [Vector3.add, Vector3.scale] at coordinate
    rw [zero_mul, zero_mul, add_zero, add_zero] at coordinate
    exact coordinate
  · have coordinate := congrArg Vector3.r expansion
    dsimp only [Vector3.add, Vector3.scale] at coordinate
    rw [zero_mul, zero_mul, add_zero, add_zero] at coordinate
    exact coordinate
  · have coordinate := congrArg Vector3.s expansion
    dsimp only [Vector3.add, Vector3.scale] at coordinate
    rw [zero_mul, zero_mul, add_zero, add_zero] at coordinate
    exact coordinate

/-- The interpolant covector multiplied by the original tetrahedron determinant. -/
private def valueCovector (vertices : Fin 4 → Vector3 Rational) (values : Fin 4 → Rational) :
    Vector3 Rational :=
  (vertexBasis vertices).adjugate.transpose.rowMul (valueDifferences values)

/-- The original spatial direction reads the scaled affine directional value. -/
private theorem directionPosition_dot_covector (vertices : Fin 4 → Vector3 Rational)
    (values : Fin 4 → Rational) (change : Fin 4 → Rational) (total : sumFin change = 0) :
    (directionPosition change vertices).dot (valueCovector vertices values) =
      orientationDeterminant vertices * sumFin (fun index => change index * values index) := by
  let basis := vertexBasis vertices
  let differences := valueDifferences values
  let normal := valueCovector vertices values
  have dotAdjugate (vector : Vector3 Rational) :
      vector.dot normal = (basis.adjugate.rowMul vector).dot differences := by
    change vector.dot (basis.adjugate.transpose.rowMul differences) = _
    let adjugate := basis.adjugate
    change vector.dot (adjugate.transpose.rowMul differences) = (adjugate.rowMul vector).dot differences
    unfold Matrix3.rowMul Matrix3.transpose Vector3.dot
    ring1

  change (directionPosition change vertices).dot normal = _
  rw [directionPosition_eq_basis change vertices total, dotAdjugate, Matrix3.rowMul_mul, Matrix3.mul_adjugate,
    Matrix3.rowMul_scale, Matrix3.rowMul_identity, Vector3.dot_scale_left]
  rw [affineDirection_eq_reduced change values total]
  rfl

/-- Two transverse directions have oriented volumes in the ratio of their original affine directional values. -/
public theorem directionPosition_det_mul_reading (vertices : Fin 4 → Vector3 Rational)
    (values : Fin 4 → Rational) (original : orientationDeterminant vertices ≠ 0)
    (first second third fourth : Fin 4 → Rational) (firstTotal : sumFin first = 0)
    (secondTotal : sumFin second = 0) (thirdTotal : sumFin third = 0) (fourthTotal : sumFin fourth = 0)
    (firstZero : sumFin (fun index => first index * values index) = 0)
    (secondZero : sumFin (fun index => second index * values index) = 0) :
    Vector3.determinant (directionPosition first vertices) (directionPosition second vertices)
        (directionPosition third vertices) * sumFin (fun index => fourth index * values index) =
      Vector3.determinant (directionPosition first vertices) (directionPosition second vertices)
        (directionPosition fourth vertices) * sumFin (fun index => third index * values index) := by
  let a := directionPosition first vertices
  let b := directionPosition second vertices
  let c := directionPosition third vertices
  let d := directionPosition fourth vertices
  let normal := valueCovector vertices values
  let determinant := orientationDeterminant vertices
  let firstRead := sumFin (fun index => third index * values index)
  let lastRead := sumFin (fun index => fourth index * values index)
  have pair := directionPosition_dot_covector vertices values
  have aZero : a.dot normal = 0 := by rw [pair first firstTotal, firstZero, mul_zero]
  have bZero : b.dot normal = 0 := by rw [pair second secondTotal, secondZero, mul_zero]
  have related := congrArg (fun vector : Vector3 Rational => vector.dot d)
    (determinant_mul_covector a b c normal aZero bZero)
  rw [Vector3.dot_scale_left, Vector3.dot_scale_left, Vector3.dot_comm normal d,
    Vector3.scalar_triple_product, pair third thirdTotal, pair fourth fourthTotal] at related
  apply Fraction.mul_left_cancel_of_nonzero original
  change determinant * (Vector3.determinant a b c * lastRead) =
    determinant * (Vector3.determinant a b d * firstRead)
  calc
    _ = Vector3.determinant a b c * (determinant * lastRead) := by ring1
    _ = (determinant * firstRead) * Vector3.determinant a b d := related.symm
    _ = _ := by ring1

/-- Two noncollinear directions in a linear level plane form a frame with any transverse direction.

The affine readings come from the same original tetrahedral vertices as
the spatial directions. The adjugate realizes the corresponding covector
after multiplication by the nonzero tetrahedral orientation determinant.
-/
public theorem directionPosition_det_ne_zero (vertices : Fin 4 → Vector3 Rational) (values : Fin 4 → Rational)
    (original : orientationDeterminant vertices ≠ 0)
    (first second third : Fin 4 → Rational) (firstTotal : sumFin first = 0)
    (secondTotal : sumFin second = 0) (thirdTotal : sumFin third = 0)
    (firstZero : sumFin (fun index => first index * values index) = 0)
    (secondZero : sumFin (fun index => second index * values index) = 0)
    (thirdNonzero : sumFin (fun index => third index * values index) ≠ 0)
    (noncollinear : (directionPosition first vertices).cross (directionPosition second vertices) ≠ Vector3.zero) :
    Vector3.determinant (directionPosition first vertices) (directionPosition second vertices)
      (directionPosition third vertices) ≠ 0 := by
  let normal := valueCovector vertices values
  have pair := directionPosition_dot_covector vertices values
  have firstNormal : (directionPosition first vertices).dot normal = 0 := by
    rw [pair first firstTotal, firstZero, mul_zero]
  have secondNormal : (directionPosition second vertices).dot normal = 0 := by
    rw [pair second secondTotal, secondZero, mul_zero]
  have thirdNormal : (directionPosition third vertices).dot normal ≠ 0 := by
    rw [pair third thirdTotal]
    exact Fraction.Field.mul_ne_zero_direct original thirdNonzero
  have compared := determinant_mul_covector _ _ (directionPosition third vertices) normal firstNormal secondNormal
  intro vanished
  rw [vanished] at compared
  apply noncollinear
  have scalar (coordinate : Vector3 Rational → Rational)
      (read : ∀ scalar vector, coordinate (Vector3.scale scalar vector) = scalar * coordinate vector)
      (zero : coordinate (Vector3.zero : Vector3 Rational) = 0) :
      coordinate ((directionPosition first vertices).cross (directionPosition second vertices)) =
        coordinate Vector3.zero := by
    have equal := congrArg coordinate compared
    rw [read, read, zero_mul, ← mul_zero ((directionPosition third vertices).dot normal), ← zero] at equal
    exact Fraction.mul_left_cancel_of_nonzero thirdNormal equal
  exact Vector3.ext (scalar Vector3.t (fun _ _ => rfl) rfl)
    (scalar Vector3.r (fun _ _ => rfl) rfl) (scalar Vector3.s (fun _ _ => rfl) rfl)

/-- The homogeneous determinant in the original coordinates gives the same oriented spatial volume. -/
private theorem determinant_position (base : Barycentric) (first second third : Fin 4 → Rational)
    (firstTotal : sumFin first = 0) (secondTotal : sumFin second = 0) (thirdTotal : sumFin third = 0)
    (vertices : Fin 4 → Vector3 Rational) :
    Vector3.determinant (directionPosition first vertices) (directionPosition second vertices)
        (directionPosition third vertices) =
      weightDet base.weight first second third * orientationDeterminant vertices := by
  rw [weightDet_reduced base first second third firstTotal secondTotal thirdTotal,
    directionPosition_eq_basis first vertices firstTotal, directionPosition_eq_basis second vertices secondTotal,
    directionPosition_eq_basis third vertices thirdTotal]
  exact Matrix3.determinant_mul (rows (reduced first) (reduced second) (reduced third)) (vertexBasis vertices)

/-- The false and true scaling factors applied to the ambient weight arrays. -/
private def clockScale (point : Barycentric) (labels : Fin 4 → Bool) (time : Rational) (index : Fin 4) : Rational :=
  if labels index then time / point.mass labels true else (1 - time) / point.mass labels false

/-- The actual clock point reweights the original mixed point at every vertex. -/
private theorem atTime_reweight (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (index : Fin 4) :
    ((point.fiber labels mixed).atTime time lower upper).weight index =
      clockScale point labels time index * point.weight index := by
  let fiber := point.fiber labels mixed
  rw [Fiber.atTime_weight]
  unfold clockScale
  cases label : labels index
  · rw [fiber.last_off index label, point.fiber_first_weight]
    change (1 - time) * ((if labels index = false then point.weight index else 0) / point.mass labels false) +
      time * 0 = ((1 - time) / point.mass labels false) * point.weight index
    rw [ite_eq_left label]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rw [fiber.first_off index label, point.fiber_last_weight]
    change (1 - time) * 0 + time * ((if labels index = true then point.weight index else 0) / point.mass labels true) =
      (time / point.mass labels true) * point.weight index
    rw [ite_eq_left label]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Reweighting the clock direction yields the exact clock component and a multiple of the new point. -/
private theorem clockDirection_reweight {labels : Fin 4 → Bool} (fiber : Fiber labels) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (falseScale trueScale : Rational) (index : Fin 4) :
    (if labels index then trueScale else falseScale) * (fiber.last.weight index - fiber.first.weight index) =
      (trueScale - falseScale) * (fiber.atTime time lower upper).weight index +
        (falseScale * time + trueScale * (1 - time)) * (fiber.last.weight index - fiber.first.weight index) := by
  rw [Fiber.atTime_weight]
  cases label : labels index
  · rw [fiber.last_off index label]
    change falseScale * (0 - fiber.first.weight index) = _
    ring1
  · rw [fiber.first_off index label]
    change trueScale * (fiber.last.weight index - 0) = _
    ring1

/-- The two remaining scale factors pay the product after retaining the two opposite original vertices. -/
private theorem productScale_ge (scale : Fin 4 → Rational) (margin a b : Rational)
    (positive : 0 ≤ margin) (aPositive : 0 ≤ a) (bPositive : 0 ≤ b)
    (bounds : ∀ index, margin ≤ scale index) (first last : Fin 4) (distinct : first ≠ last)
    (firstValue : scale first = a) (lastValue : scale last = b) :
    margin ^ 2 * (a * b) ≤ scale 0 * scale 1 * scale 2 * scale 3 := by
  have remaining (i j : Fin 4)
      (identity : (scale i * scale j) * (a * b) = scale 0 * scale 1 * scale 2 * scale 3) :
      margin ^ 2 * (a * b) ≤ scale 0 * scale 1 * scale 2 * scale 3 := by
    have paid : margin ^ 2 ≤ scale i * scale j := by
      rw [pow_two]
      exact Arithmetic.mul_le_mul_direct (bounds i) (bounds j) positive (positive.trans (bounds i))
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct paid
      (Arithmetic.mul_nonneg_direct aPositive bPositive)).trans_eq identity
  have indices : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  rcases indices first with rfl | rfl | rfl | rfl <;> rcases indices last with rfl | rfl | rfl | rfl
  all_goals try exact (distinct rfl).elim
  · exact remaining 2 3 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 1 3 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 1 2 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 2 3 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 0 3 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 0 2 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 1 3 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 0 3 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 0 1 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 1 2 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 0 2 (by rw [firstValue, lastValue]; ring1)
  · exact remaining 0 1 (by rw [firstValue, lastValue]; ring1)

/-- The original fiber frame at an interior clock differs by a strictly positive volume factor. -/
private theorem fiberTangent_determinant_scale (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (time : Rational) (lower : 0 < time) (upper : time < 1)
    (first second : Fin 4 → Rational) (firstTotal : sumFin first = 0) (secondTotal : sumFin second = 0)
    (vertices : Fin 4 → Vector3 Rational) :
    let fiber := point.fiber labels mixed
    let clock := (fiber.last.position vertices).sub (fiber.first.position vertices)
    let scale := clockScale point labels time
    let clockFactor := (1 - time) / point.mass labels false * time + time / point.mass labels true * (1 - time)
    ∃ factor, 0 < factor ∧ factor = scale 0 * scale 1 * scale 2 * scale 3 / clockFactor ∧
      Vector3.determinant (point.fiberTangent labels mixed time first vertices)
        (point.fiberTangent labels mixed time second vertices) clock =
      factor * Vector3.determinant (directionPosition first vertices) (directionPosition second vertices) clock := by
  let fiber := point.fiber labels mixed
  let next := fiber.atTime time lower.le upper.le
  let clock := fun index => fiber.last.weight index - fiber.first.weight index
  let firstSlope := point.fiberWeightSlope labels mixed time first
  let secondSlope := point.fiberWeightSlope labels mixed time second
  let scale := clockScale point labels time
  let firstRate := faceMassSlope first labels true
  let secondRate := faceMassSlope second labels true
  let falseScale := (1 - time) / point.mass labels false
  let trueScale := time / point.mass labels true
  let clockFactor := falseScale * time + trueScale * (1 - time)
  let determinant := orientationDeterminant vertices
  have clockTotal : sumFin clock = 0 := by
    change sumFin (fun index => fiber.last.weight index - fiber.first.weight index) = 0
    rw [sumFin_sub, fiber.last.total, fiber.first.total, sub_self]
  have startDet := determinant_position point first second clock firstTotal secondTotal clockTotal vertices
  have finishDet := determinant_position next firstSlope secondSlope clock
    (point.fiberWeightSlope_total labels mixed time first)
    (point.fiberWeightSlope_total labels mixed time second) clockTotal vertices
  have frameFactor := weightDet_project point.weight first second clock firstRate secondRate
  have changeDet :
      clockFactor * weightDet next.weight firstSlope secondSlope clock =
        (scale 0 * scale 1 * scale 2 * scale 3) * weightDet point.weight first second clock := by
    calc
      _ = weightDet next.weight firstSlope secondSlope
        (fun index => (trueScale - falseScale) * next.weight index + clockFactor * clock index) :=
        (weightDet_clock next.weight firstSlope secondSlope clock (trueScale - falseScale) clockFactor).symm
      _ = weightDet (fun index => scale index * point.weight index)
        (fun index => scale index * (first index - firstRate * clock index))
        (fun index => scale index * (second index - secondRate * clock index))
        (fun index => scale index * clock index) :=
        weightDet_congr (atTime_reweight point labels mixed time lower.le upper.le)
          (point.fiberWeightSlope_reweight labels mixed time first firstTotal)
          (point.fiberWeightSlope_reweight labels mixed time second secondTotal)
          (fun index => (clockDirection_reweight fiber time lower.le upper.le falseScale trueScale index).symm)
      _ = (scale 0 * scale 1 * scale 2 * scale 3) * weightDet point.weight
        (fun index => first index - firstRate * clock index)
        (fun index => second index - secondRate * clock index) clock := weightDet_diagonal _ _ _ _ _
      _ = _ := by rw [frameFactor]
  have positiveScale (index : Fin 4) : 0 < scale index := by
    change 0 < (if labels index then trueScale else falseScale)
    cases label : labels index
    · exact Field.div_pos_direct (Arithmetic.sub_pos_direct upper) mixed.1
    · exact Field.div_pos_direct lower mixed.2
  let volumeFactor := scale 0 * scale 1 * scale 2 * scale 3
  have volumePositive : 0 < volumeFactor :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (positiveScale 0) (positiveScale 1)) (positiveScale 2)) (positiveScale 3)
  have clockPositive : 0 < clockFactor :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct (Field.div_pos_direct (Arithmetic.sub_pos_direct upper) mixed.1) lower)
      (Arithmetic.mul_nonneg_direct (Field.div_pos_direct lower mixed.2).le (Arithmetic.sub_pos_direct upper).le)
  let factor := volumeFactor / clockFactor
  refine ⟨factor, Field.div_pos_direct volumePositive clockPositive, rfl, ?_⟩
  rw [fiberTangent_eq_directionPosition, fiberTangent_eq_directionPosition, ← directionPosition_sub,
    finishDet, startDet]
  apply Fraction.Field.mul_right_cancel_of_ne clockPositive.ne'
  have ratio : factor * clockFactor = volumeFactor :=
    Fraction.Field.div_mul_cancel_of_ne _ _ clockPositive.ne'
  calc
    _ = (clockFactor * weightDet next.weight firstSlope secondSlope clock) * determinant := by ring1
    _ = volumeFactor * (weightDet point.weight first second clock * determinant) := by
      rw [changeDet]
      ring1
    _ = (factor * (weightDet point.weight first second clock * determinant)) * clockFactor := by
      rw [show (factor * (weightDet point.weight first second clock * determinant)) * clockFactor =
        (factor * clockFactor) * (weightDet point.weight first second clock * determinant) by ring1, ratio]

/-- Interior clocks keep the original face directions and transversal a spatial frame. -/
public theorem fiberTangent_determinant_ne_zero (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (time : Rational) (lower : 0 < time) (upper : time < 1)
    (first second : Fin 4 → Rational) (firstTotal : sumFin first = 0) (secondTotal : sumFin second = 0)
    (vertices : Fin 4 → Vector3 Rational)
    (frame : Vector3.determinant (directionPosition first vertices) (directionPosition second vertices)
      (((point.fiber labels mixed).last.position vertices).sub ((point.fiber labels mixed).first.position vertices))
        ≠ 0) :
    Vector3.determinant (point.fiberTangent labels mixed time first vertices)
      (point.fiberTangent labels mixed time second vertices)
      (((point.fiber labels mixed).last.position vertices).sub ((point.fiber labels mixed).first.position vertices))
        ≠ 0 := by
  obtain ⟨factor, positive, _, same⟩ :=
    point.fiberTangent_determinant_scale labels mixed time lower upper first second firstTotal secondTotal vertices
  rw [same]
  exact Fraction.Field.mul_ne_zero_direct positive.ne' frame

/-- Transport a positive original oriented volume to its actual interior fiber clock. -/
public theorem fiberTangent_determinant_pos (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (time : Rational) (lower : 0 < time) (upper : time < 1)
    (first second : Fin 4 → Rational) (firstTotal : sumFin first = 0) (secondTotal : sumFin second = 0)
    (vertices : Fin 4 → Vector3 Rational)
    (frame : 0 < Vector3.determinant (directionPosition first vertices) (directionPosition second vertices)
      (((point.fiber labels mixed).last.position vertices).sub ((point.fiber labels mixed).first.position vertices))) :
    0 < Vector3.determinant (point.fiberTangent labels mixed time first vertices)
      (point.fiberTangent labels mixed time second vertices)
      (((point.fiber labels mixed).last.position vertices).sub
        ((point.fiber labels mixed).first.position vertices)) := by
  obtain ⟨factor, positive, _, same⟩ :=
    point.fiberTangent_determinant_scale labels mixed time lower upper first second firstTotal secondTotal vertices
  rw [same]
  exact Arithmetic.mul_pos_direct positive frame

/-- A common distance from the two original clock endpoints buys a squared lower volume factor. -/
public theorem fiberTangent_determinant_ge (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (time margin : Rational) (positive : 0 < margin)
    (firstMargin : margin ≤ time) (lastMargin : margin ≤ 1 - time)
    (firstVertex : { index : Fin 4 // labels index = false })
    (lastVertex : { index : Fin 4 // labels index = true })
    (first second : Fin 4 → Rational) (firstTotal : sumFin first = 0) (secondTotal : sumFin second = 0)
    (vertices : Fin 4 → Vector3 Rational)
    (frame : 0 ≤ Vector3.determinant (directionPosition first vertices) (directionPosition second vertices)
      (((point.fiber labels mixed).last.position vertices).sub ((point.fiber labels mixed).first.position vertices))) :
    let fiber := point.fiber labels mixed
    let clock := (fiber.last.position vertices).sub (fiber.first.position vertices)
    margin ^ 2 * Vector3.determinant (directionPosition first vertices) (directionPosition second vertices) clock ≤
      Vector3.determinant (point.fiberTangent labels mixed time first vertices)
        (point.fiberTangent labels mixed time second vertices) clock := by
  let scale := clockScale point labels time
  let a := (1 - time) / point.mass labels false
  let b := time / point.mass labels true
  have lower := positive.trans_le firstMargin
  have upper := positive.trans_le lastMargin
  have before := Arithmetic.lt_of_sub_pos_direct upper
  obtain ⟨factor, _, readback, identity⟩ :=
    point.fiberTangent_determinant_scale labels mixed time lower before first second firstTotal secondTotal vertices
  have aPositive : 0 < a := Field.div_pos_direct upper mixed.1
  have bPositive : 0 < b := Field.div_pos_direct lower mixed.2
  have productPositive := Arithmetic.mul_pos_direct aPositive bPositive
  have bounds (index : Fin 4) : margin ≤ scale index := by
    have scaled (side : Bool) : margin * point.mass labels side ≤ margin :=
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (point.mass_le_one labels side) positive.le).trans_eq
        (Fraction.Field.mul_one_direct margin)
    change margin ≤ if labels index then b else a
    cases selected : labels index
    · exact (Field.le_div_iff_pos mixed.1).2 ((scaled false).trans lastMargin)
    · exact (Field.le_div_iff_pos mixed.2).2 ((scaled true).trans firstMargin)
  have distinct : firstVertex.val ≠ lastVertex.val := fun equal =>
    Bool.false_ne_true (firstVertex.property.symm.trans ((congrArg labels equal).trans lastVertex.property))
  have takeFirst : scale firstVertex.val = a := by
    change (if labels firstVertex.val then b else a) = a
    rw [firstVertex.property, ite_eq_right Bool.false_ne_true]
  have takeLast : scale lastVertex.val = b := by
    change (if labels lastVertex.val then b else a) = b
    rw [lastVertex.property, ite_eq_left rfl]
  have original : a * time + b * (1 - time) = a * b := by
    have x : a * point.mass labels false = 1 - time :=
      Fraction.Field.div_mul_cancel_of_ne _ _ mixed.1.ne'
    have y : b * point.mass labels true = time :=
      Fraction.Field.div_mul_cancel_of_ne _ _ mixed.2.ne'
    calc
      _ = a * (b * point.mass labels true) + b * (a * point.mass labels false) := by rw [x, y]
      _ = a * b * (point.mass labels false + point.mass labels true) := by ring1
      _ = _ := by rw [point.mass_add labels, Fraction.Field.mul_one_direct]
  have lowerFactor : margin ^ 2 ≤ factor := by
    change factor = (scale 0 * scale 1 * scale 2 * scale 3) / (a * time + b * (1 - time)) at readback
    rw [readback, original]
    exact (Field.le_div_iff_pos productPositive).2
      (productScale_ge scale margin a b positive.le aPositive.le bPositive.le bounds
        firstVertex.val lastVertex.val distinct takeFirst takeLast)
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct lowerFactor frame).trans_eq identity.symm

end Barycentric

end Purelib.Geometry.Space.Tetrahedron
