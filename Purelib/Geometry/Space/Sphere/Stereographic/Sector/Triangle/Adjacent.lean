module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Compact transitions between neighboring stereographic triangles -/

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The clockwise neighbor of the original quadrant, including the cycle from zero to three. -/
@[expose] public def previousQuadrant (quarter : Quadrant) : Quadrant :=
  quarter.next.next.next

/-- The original finite quadrant indices exhaust the four rotations. -/
private theorem quadrantCases : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3 :=
  by decide

/-- Re-express a source point in the clockwise neighbor's native axes. -/
private theorem previous_axes (quarter : Quadrant) (point : Point Rational) :
    Quadrant.unrotate (previousQuadrant quarter) (Quadrant.rotate quarter point) = ⟨-point.y, point.x⟩ := by
  rcases quadrantCases quarter with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · change (⟨-point.y, -(-point.x)⟩ : Point Rational) = _
    exact Point.ext rfl (by ring1)
  · change (⟨-point.y, -(-point.x)⟩ : Point Rational) = _
    exact Point.ext rfl (by ring1)

/-- Re-express a source point in the counterclockwise neighbor's native axes. -/
private theorem next_axes (quarter : Quadrant) (point : Point Rational) :
    Quadrant.unrotate quarter.next (Quadrant.rotate quarter point) = ⟨point.y, -point.x⟩ := by
  rcases quadrantCases quarter with rfl | rfl | rfl | rfl
  · rfl
  · change (⟨-(-point.y), -point.x⟩ : Point Rational) = _
    exact Point.ext (by ring1) rfl
  · change (⟨-(-point.y), -point.x⟩ : Point Rational) = _
    exact Point.ext (by ring1) rfl
  · rfl

/-- Read the same physical point as an original rotation of its source sector coordinates. -/
private theorem forward_axes (quarter : Quadrant) (point : Point Rational) :
    let native := Quadrant.unrotate quarter point
    let q := 1 + native.y * native.y
    let h := native.x * (1 + native.y)
    let vertical := native.y * (q + h)
    (toSector quarter).eval point = Quadrant.rotate quarter ⟨h / q, vertical / q⟩ := by
  exact ((Quadrant.rotate_unrotate quarter ((toSector quarter).eval point)).symm).trans
    (congrArg (Quadrant.rotate quarter) (toSector_coordinates quarter point))

/-- Read a quotient of a negated numerator in the signed target axes. -/
private theorem neg_quotient (numerator denominator : Rational) :
    -(numerator / denominator) = (-numerator) / denominator := by
  simp only [Field.div_eq_mul_inv_direct]
  ring1

/-- The literal polynomial axes of the original inverse quadrant rotation. -/
private def sourceTables (quarter : Quadrant) : Point (Sparse Rational 2) :=
  let x := Sparse.atom 0
  let y := Sparse.atom 1
  if quarter.val = 0 then ⟨x, y⟩
  else if quarter.val = 1 then ⟨y, -x⟩
  else if quarter.val = 2 then ⟨-x, -y⟩
  else ⟨-y, x⟩

/-- Read the exact original local point from the literal native source axes. -/
private theorem sourceTables_eval (quarter : Quadrant) (point : Point Rational) :
    let tables := sourceTables quarter
    (⟨tables.x.eval (environment point), tables.y.eval (environment point)⟩ : Point Rational) =
      Quadrant.unrotate quarter point := by
  let env := environment point
  let x : Sparse Rational 2 := Sparse.atom 0
  let y : Sparse Rational 2 := Sparse.atom 1
  have first : x.eval env = point.x := (Sparse.eval_atom env 0).trans (Point.environment_zero point)
  have second : y.eval env = point.y := (Sparse.eval_atom env 1).trans (Point.environment_one point)
  have negativeFirst := (Sparse.eval_neg env x).trans (congrArg Neg.neg first)
  have negativeSecond := (Sparse.eval_neg env y).trans (congrArg Neg.neg second)
  rcases quadrantCases quarter with rfl | rfl | rfl | rfl
  · exact Point.ext first second
  · exact Point.ext second negativeFirst
  · exact Point.ext negativeFirst negativeSecond
  · exact Point.ext negativeSecond first

/-- Rotate two polynomial numerators by the actual target quadrant with no denominator arithmetic. -/
private def targetTables (quarter : Quadrant) (numerators : Point (Sparse Rational 2)) :
    Point (Sparse Rational 2) :=
  if quarter.val = 0 then numerators
  else if quarter.val = 1 then ⟨-numerators.y, numerators.x⟩
  else if quarter.val = 2 then ⟨-numerators.x, -numerators.y⟩
  else ⟨numerators.y, -numerators.x⟩

/-- Rotate the two retained quotients in the target's actual global coordinate axes. -/
private theorem targetTables_eval (quarter : Quadrant) (numerators : Point (Sparse Rational 2))
    (denominator : Sparse Rational 2) (point : Point Rational) :
    let env := environment point
    let rotated := targetTables quarter numerators
    (⟨rotated.x.eval env / denominator.eval env, rotated.y.eval env / denominator.eval env⟩ : Point Rational) =
      Quadrant.rotate quarter ⟨numerators.x.eval env / denominator.eval env,
        numerators.y.eval env / denominator.eval env⟩ := by
  let env := environment point
  let scale := denominator.eval env
  have negative (poly : Sparse Rational 2) : (-poly).eval env / scale = -(poly.eval env / scale) :=
    (congrArg (fun value => value / scale) (Sparse.eval_neg env poly)).trans (neg_quotient _ _).symm
  rcases quadrantCases quarter with rfl | rfl | rfl | rfl
  · rfl
  · exact Point.ext (negative numerators.y) rfl
  · exact Point.ext (negative numerators.x) (negative numerators.y)
  · exact Point.ext rfl (negative numerators.x)

/-- The two clockwise-neighbor scalar numerators and their common denominator in native axes. -/
private def previousTables {K : Type*} [OfNat K 1] [Add K] [Sub K] [Mul K] [Neg K] (native : Point K) : Point K × K :=
  let u := native.x
  let v := native.y
  let q := 1 + v * v
  let h := u * (1 + v)
  let vertical := v * (q + h)
  let difference := h - v * (1 - v)
  ⟨⟨-v * (difference * difference + (1 - v) * (1 - v)), h * (1 - v)⟩, (1 - v) * (q - vertical)⟩

/-- The two counterclockwise-neighbor scalar numerators and their common denominator in native axes. -/
private def nextTables {K : Type*} [OfNat K 1] [Add K] [Sub K] [Mul K] [Neg K] (native : Point K) : Point K × K :=
  let u := native.x
  let v := native.y
  let q := 1 + v * v
  let h := u * (1 + v)
  let vertical := v * (q + h)
  let s := u + v
  let difference := q + u * (v - 1)
  ⟨⟨vertical * (s * s + 1), -u * difference⟩, (q + u * v) * difference⟩

/-- Install the actual target rotation around two polynomial numerators with a shared denominator. -/
private def withTargetAxes (target : Quadrant) (tables : Point (Sparse Rational 2) × Sparse Rational 2) :
    RationalMap :=
  let rotated := targetTables target tables.1
  ⟨⟨rotated.x, tables.2⟩, ⟨rotated.y, tables.2⟩⟩

/-- The clockwise transition between the actual original stereographic triangles.

The outer target rotation changes only the signed numerators. Both
coordinates retain one common denominator in the original source axes.
-/
public def adjacentPrevious (quarter : Quadrant) : RationalMap :=
  withTargetAxes (previousQuadrant quarter) (previousTables (sourceTables quarter))

/-- The counterclockwise transition between the actual original stereographic triangles.

Both coordinates use the compact local polynomials and retain the actual
target rotation and source orientation.
-/
public def adjacentNext (quarter : Quadrant) : RationalMap :=
  withTargetAxes quarter.next (nextTables (sourceTables quarter))

/-- The literal scalar one in the sparse chart reads one in the native rational plane. -/
private theorem one_eval (env : Fin 2 → Rational) : (1 : Sparse Rational 2).eval env = 1 :=
  Sparse.eval_constant env 1

/-- Sparse addition in the shared polynomial formulas reads rational addition. -/
private theorem add_eval (env : Fin 2 → Rational) (left right : Sparse Rational 2) :
    (left + right).eval env = left.eval env + right.eval env :=
  Sparse.eval_add env left right

/-- Sparse subtraction in the shared polynomial formulas reads rational subtraction. -/
private theorem sub_eval (env : Fin 2 → Rational) (left right : Sparse Rational 2) :
    (left - right).eval env = left.eval env - right.eval env :=
  Sparse.eval_sub env left right

/-- Sparse multiplication in the shared polynomial formulas reads rational multiplication. -/
private theorem mul_eval (env : Fin 2 → Rational) (left right : Sparse Rational 2) :
    (left * right).eval env = left.eval env * right.eval env :=
  Sparse.eval_mul env left right

/-- Sparse negation in the shared polynomial formulas reads rational negation. -/
private theorem neg_eval (env : Fin 2 → Rational) (input : Sparse Rational 2) :
    (-input).eval env = -input.eval env :=
  Sparse.eval_neg env input

/-- Evaluate the factored clockwise-neighbor polynomials in their same original native axes. -/
private theorem previousTables_eval (quarter : Quadrant) (point : Point Rational) :
    let tables := previousTables (sourceTables quarter)
    let env := environment point
    let native := previousTables (Quadrant.unrotate quarter point)
    ((⟨tables.1.x.eval env, tables.1.y.eval env⟩ : Point Rational), tables.2.eval env) = native := by
  have first : (sourceTables quarter).x.eval (environment point) = (Quadrant.unrotate quarter point).x :=
    congrArg Point.x (sourceTables_eval quarter point)
  have second : (sourceTables quarter).y.eval (environment point) = (Quadrant.unrotate quarter point).y :=
    congrArg Point.y (sourceTables_eval quarter point)
  apply Prod.ext
  · apply Point.ext <;> dsimp only [-eq_self, -iff_self, previousTables] <;>
      simp only [-eq_self, -iff_self, one_eval, add_eval, sub_eval, mul_eval, neg_eval, first, second] <;> rfl
  · dsimp only [-eq_self, -iff_self, previousTables]
    simp only [-eq_self, -iff_self, one_eval, add_eval, sub_eval, mul_eval, first, second]
    rfl

/-- Evaluate the factored counterclockwise-neighbor polynomials in their same original native axes. -/
private theorem nextTables_eval (quarter : Quadrant) (point : Point Rational) :
    let tables := nextTables (sourceTables quarter)
    let env := environment point
    let native := nextTables (Quadrant.unrotate quarter point)
    ((⟨tables.1.x.eval env, tables.1.y.eval env⟩ : Point Rational), tables.2.eval env) = native := by
  have first : (sourceTables quarter).x.eval (environment point) = (Quadrant.unrotate quarter point).x :=
    congrArg Point.x (sourceTables_eval quarter point)
  have second : (sourceTables quarter).y.eval (environment point) = (Quadrant.unrotate quarter point).y :=
    congrArg Point.y (sourceTables_eval quarter point)
  apply Prod.ext
  · apply Point.ext <;> dsimp only [-eq_self, -iff_self, nextTables] <;>
      simp only [-eq_self, -iff_self, one_eval, add_eval, sub_eval, mul_eval, neg_eval, first, second] <;> rfl
  · dsimp only [-eq_self, -iff_self, nextTables]
    simp only [-eq_self, -iff_self, one_eval, add_eval, sub_eval, mul_eval, first, second]
    rfl

/-- The target inverse's original common denominator at an actual local sector point. -/
private def inverseDenominator (point : Point Rational) : Rational :=
  (1 + point.x) * (1 + point.x + point.y)

/-- The original two unrotated inverse quotients before cancellation. -/
private def inverseCoordinates (point : Point Rational) : Point Rational :=
  let first := 1 + point.x
  let last := first + point.y
  ⟨point.x * (first * first + point.y * point.y) / inverseDenominator point,
    point.y * last / inverseDenominator point⟩

/-- Divide both coordinates by the same homogeneous scale. -/
private def divide (point : Point Rational) (denominator : Rational) : Point Rational :=
  ⟨point.x / denominator, point.y / denominator⟩

/-- Cancel a common homogeneous factor only when the original inverse quotients are defined. -/
private theorem reduced_inverse (first last q common : Rational) (reduced : Point Rational × Rational)
    (qNonzero : q ≠ 0) (original : inverseDenominator (divide ⟨first, last⟩ q) ≠ 0)
    (denominator : (q + first) * (q + first + last) * q = common * reduced.2)
    (numeratorX : first * ((q + first) * (q + first) + last * last) = common * reduced.1.x)
    (numeratorY : last * (q + first + last) * q = common * reduced.1.y) :
    reduced.2 ≠ 0 ∧ inverseCoordinates (divide ⟨first, last⟩ q) = divide reduced.1 reduced.2 := by
  let input := divide ⟨first, last⟩ q
  let initial := 1 + input.x
  let total := initial + input.y
  let multiplier := q * q * q
  have firstRead : input.x * q = first := Field.div_mul_cancel_of_ne _ _ qNonzero
  have lastRead : input.y * q = last := Field.div_mul_cancel_of_ne _ _ qNonzero
  have initialRead : initial * q = q + first := by
    calc
      _ = q + input.x * q := by dsimp only [initial]; ring1
      _ = _ := by rw [firstRead]
  have totalRead : total * q = q + first + last := by
    calc
      _ = initial * q + input.y * q := by dsimp only [total]; ring1
      _ = _ := by rw [initialRead, lastRead]
  have denominatorRead : inverseDenominator input * multiplier = common * reduced.2 := by
    calc
      _ = (initial * q) * (total * q) * q := by dsimp only [inverseDenominator, initial, total, multiplier]; ring1
      _ = _ := by rw [initialRead, totalRead, denominator]
  have multiplierNonzero := Field.mul_ne_zero_direct (Field.mul_ne_zero_direct qNonzero qNonzero) qNonzero
  have denomNonzero : reduced.2 ≠ 0 := by
    intro zero
    apply Field.mul_ne_zero_direct original multiplierNonzero
    rw [denominatorRead, zero, Field.mul_zero_direct]
  have quotient (originalNumerator reducedNumerator : Rational)
      (numeratorRead : originalNumerator * multiplier = common * reducedNumerator) :
      originalNumerator / inverseDenominator input = reducedNumerator / reduced.2 := by
    apply Field.div_eq_div_of_cross_mul original denomNonzero
    apply Field.mul_right_cancel_of_ne multiplierNonzero
    calc
      _ = (originalNumerator * multiplier) * reduced.2 := by ring1
      _ = (common * reducedNumerator) * reduced.2 := by rw [numeratorRead]
      _ = reducedNumerator * (common * reduced.2) := by ring1
      _ = reducedNumerator * (inverseDenominator input * multiplier) := by rw [denominatorRead]
      _ = _ := by ring1
  refine ⟨denomNonzero, Point.ext (quotient _ _ ?_) (quotient _ _ ?_)⟩
  · change input.x * (initial * initial + input.y * input.y) * multiplier = common * reduced.1.x
    calc
      _ = (input.x * q) * ((initial * q) * (initial * q) + (input.y * q) * (input.y * q)) := by
        dsimp only [multiplier]; ring1
      _ = _ := by rw [firstRead, initialRead, lastRead, numeratorX]
  · change input.y * total * multiplier = common * reduced.1.y
    calc
      _ = (input.y * q) * (total * q) * q := by dsimp only [multiplier]; ring1
      _ = _ := by rw [lastRead, totalRead, numeratorY]

/-- Recover the original map domain and its reading from reduced native axes. -/
private theorem read_transition (target : Quadrant) (tables : Point (Sparse Rational 2) × Sparse Rational 2)
    (reduced : Point Rational × Rational) (point physical first : Point Rational)
    (inside : Sector.Contains target physical)
    (actual : Quadrant.unrotate target physical = first)
    (tableRead : ((⟨tables.1.x.eval (environment point), tables.1.y.eval (environment point)⟩ : Point Rational),
      tables.2.eval (environment point)) = reduced)
    (reduce : inverseDenominator first ≠ 0 → reduced.2 ≠ 0 ∧ inverseCoordinates first = divide reduced.1 reduced.2) :
    (withTargetAxes target tables).Defined point ∧
      (withTargetAxes target tables).eval point = (fromSector target).eval physical := by
  have original := (fromSector_defined target physical inside).1
  have sameDenominator : (fromSector target).x.denominator.eval (environment physical) = inverseDenominator first :=
    (fromSector_denominator_eval target physical).trans (congrArg inverseDenominator actual)
  have result := reduce (fun zero => original (sameDenominator.trans zero))
  have nonzero : tables.2.eval (environment point) ≠ 0 := fun zero =>
    result.1 ((congrArg Prod.snd tableRead).symm.trans zero)
  refine ⟨⟨nonzero, nonzero⟩, ?_⟩
  have reading : (withTargetAxes target tables).eval point = Quadrant.rotate target (divide reduced.1 reduced.2) :=
    (targetTables_eval target tables.1 tables.2 point).trans
      (congrArg (fun data : Point Rational × Rational => Quadrant.rotate target (divide data.1 data.2)) tableRead)
  have localRead : Quadrant.unrotate target ((fromSector target).eval physical) = divide reduced.1 reduced.2 := by
    rw [fromSector_coordinates, actual]
    exact result.2
  exact reading.trans (((Quadrant.rotate_unrotate target ((fromSector target).eval physical)).symm).trans
    (congrArg (Quadrant.rotate target) localRead)).symm

/-- The clockwise map is defined on the actual original overlap and gives the exact original inverse image. -/
public theorem adjacentPrevious_read (quarter : Quadrant) (point : Point Rational)
    (inside : Sector.Contains (previousQuadrant quarter) ((toSector quarter).eval point)) :
    (adjacentPrevious quarter).Defined point ∧
      (adjacentPrevious quarter).eval point =
        (fromSector (previousQuadrant quarter)).eval ((toSector quarter).eval point) := by
  let parameter := Quadrant.unrotate quarter point
  let u := parameter.x
  let v := parameter.y
  let q := 1 + v * v
  let h := u * (1 + v)
  let vertical := v * (q + h)
  let input := divide ⟨-vertical, h⟩ q
  have forward : Quadrant.unrotate (previousQuadrant quarter) ((toSector quarter).eval point) = input := by
    rw [forward_axes, previous_axes]
    exact Point.ext (neg_quotient _ _) rfl
  have qNonzero : q ≠ 0 := fun zero => (toSector_defined quarter point).1
    ((toSector_denominator_eval quarter point).trans zero)
  apply read_transition (previousQuadrant quarter) (previousTables (sourceTables quarter))
    (previousTables parameter) point _ input inside forward (previousTables_eval quarter point)
  intro original
  apply reduced_inverse (-vertical) h q (q * (q + h)) (previousTables parameter) qNonzero original <;>
    dsimp only [previousTables, parameter, u, v, q, h, vertical] <;> ring1

/-- The counterclockwise map is defined on the actual original overlap and reads the exact original inverse image. -/
public theorem adjacentNext_read (quarter : Quadrant) (point : Point Rational)
    (inside : Sector.Contains quarter.next ((toSector quarter).eval point)) :
    (adjacentNext quarter).Defined point ∧
      (adjacentNext quarter).eval point = (fromSector quarter.next).eval ((toSector quarter).eval point) := by
  let parameter := Quadrant.unrotate quarter point
  let u := parameter.x
  let v := parameter.y
  let q := 1 + v * v
  let h := u * (1 + v)
  let vertical := v * (q + h)
  let input := divide ⟨vertical, -h⟩ q
  have forward : Quadrant.unrotate quarter.next ((toSector quarter).eval point) = input := by
    rw [forward_axes, next_axes]
    exact Point.ext rfl (neg_quotient _ _)
  have qNonzero : q ≠ 0 := fun zero => (toSector_defined quarter point).1
    ((toSector_denominator_eval quarter point).trans zero)
  apply read_transition quarter.next (nextTables (sourceTables quarter))
    (nextTables parameter) point _ input inside forward (nextTables_eval quarter point)
  intro original
  apply reduced_inverse vertical (-h) q (q * (1 + v) * (1 + v)) (nextTables parameter) qNonzero original <;>
    dsimp only [nextTables, parameter, u, v, q, h, vertical] <;> ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
