module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Triangulating the linear zero section with two vertices on each side

The signed masses of a zero point split into two negative and two
positive entries. Matching the two first entries up to their minimum
leaves at most one off-diagonal match. The resulting convex coordinates
select one of the two section triangles along the same diagonal.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

set_option genInjectivity false in
/-- The original vertex values of a two-by-two linear zero section.

Indices zero and one are on its negative side. Indices two and three
are on its positive side. The four crossings use these same indices.
-/
public structure Quadrilateral (values : Fin 4 → Rational) : Prop where
  /-- The value at the first negative vertex. -/
  negativeZero : values 0 < 0
  /-- The value at the second negative vertex. -/
  negativeOne : values 1 < 0
  /-- The value at the first positive vertex. -/
  positiveTwo : 0 < values 2
  /-- The value at the second positive vertex. -/
  positiveThree : 0 < values 3

namespace Quadrilateral

/-- The vertex labels of the original two-by-two section. -/
@[expose] public def labels (index : Fin 4) : Bool := decide (2 ≤ index.val)

/-- Enumerate the four entries of the original zero section. -/
private def four {A : Type} (a b c d : A) : Fin 4 → A :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

/-- Reading a four-entry finite sum is the same four scalar additions. -/
private theorem sum_four (values : Fin 4 → Rational) :
    sumFin values = values 0 + values 1 + values 2 + values 3 := by
  rewrite [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
  change values 0 + (values 1 + (values 2 + (values 3 + 0))) = _
  ring1

/-- The four fixed positions exhaust the original ordered vertex type. -/
private theorem positions (index : Fin 4) : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
  (show ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 by decide +kernel) index

/-- Construct the actual fiber with two supplied unit coordinates on its original opposite edges.

Each pair of complementary weights is placed at its same original
vertex indices. The resulting two endpoints have disjoint support.
-/
public def fiberAt (first last : Rational) (firstUnit : 0 ≤ first ∧ first ≤ 1)
    (lastUnit : 0 ≤ last ∧ last ≤ 1) : Fiber labels where
  first :=
    ⟨four (1 - first) first 0 0, by
      intro index
      rcases positions index with rfl | rfl | rfl | rfl
      · exact Arithmetic.sub_nonneg_direct firstUnit.2
      · exact firstUnit.1
      · exact Basic.le_refl _
      · exact Basic.le_refl _, by
      rw [sum_four]
      change 1 - first + first + 0 + 0 = 1
      ring1⟩
  last :=
    ⟨four 0 0 (1 - last) last, by
      intro index
      rcases positions index with rfl | rfl | rfl | rfl
      · exact Basic.le_refl _
      · exact Basic.le_refl _
      · exact Arithmetic.sub_nonneg_direct lastUnit.2
      · exact lastUnit.1, by
      rw [sum_four]
      change 0 + 0 + (1 - last) + last = 1
      ring1⟩
  first_off := by
    intro index onLast
    rcases positions index with rfl | rfl | rfl | rfl
    · exact (Bool.false_ne_true onLast).elim
    · exact (Bool.false_ne_true onLast).elim
    · exact rfl
    · exact rfl
  last_off := by
    intro index onFirst
    rcases positions index with rfl | rfl | rfl | rfl
    · exact rfl
    · exact rfl
    · exact (Bool.false_ne_true onFirst.symm).elim
    · exact (Bool.false_ne_true onFirst.symm).elim

/-- The constructed fiber reads both original normalized edge coordinates exactly. -/
public theorem fiberAt_coordinates (first last : Rational) (firstUnit : 0 ≤ first ∧ first ≤ 1)
    (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    let fiber := fiberAt first last firstUnit lastUnit
    fiber.first.weight 1 = first ∧ fiber.last.weight 3 = last :=
  ⟨rfl, rfl⟩

/-- The original false endpoint reads the affine value on its two ordered vertices. -/
public theorem first_affine (fiber : Fiber labels) (values : Fin 4 → Rational) :
    fiber.first.affine values = values 0 + fiber.first.weight 1 * (values 1 - values 0) := by
  have offTwo := fiber.first_off 2 (by decide +kernel)
  have offThree := fiber.first_off 3 (by decide +kernel)
  have total := fiber.first.total
  rw [sum_four, offTwo, offThree, add_zero, add_zero] at total
  have first : fiber.first.weight 0 = 1 - fiber.first.weight 1 := by
    rw [← total]
    ring1
  change sumFin (fun index => fiber.first.weight index * values index) = _
  rw [sum_four, offTwo, offThree, zero_mul, zero_mul, add_zero, add_zero, first]
  ring1

/-- The original true endpoint reads the affine value on its two ordered vertices. -/
public theorem last_affine (fiber : Fiber labels) (values : Fin 4 → Rational) :
    fiber.last.affine values = values 2 + fiber.last.weight 3 * (values 3 - values 2) := by
  have offZero := fiber.last_off 0 (by decide +kernel)
  have offOne := fiber.last_off 1 (by decide +kernel)
  have total := fiber.last.total
  rw [sum_four, offZero, offOne, zero_add, zero_add] at total
  have first : fiber.last.weight 2 = 1 - fiber.last.weight 3 := by
    rw [← total]
    ring1
  change sumFin (fun index => fiber.last.weight index * values index) = _
  rw [sum_four, offZero, offOne, zero_mul, zero_mul, zero_add, zero_add, first]
  ring1

/-- The zero points on the four original sign-changing edges, ordered by their two endpoints. -/
public def corner {values : Fin 4 → Rational} (cut : Quadrilateral values) : Fin 4 → Barycentric :=
  four (Fiber.affineEdgePoint (labels := labels) 0 2 (by decide) (by decide) values
      cut.negativeZero cut.positiveTwo)
    (Fiber.affineEdgePoint (labels := labels) 0 3 (by decide) (by decide) values
      cut.negativeZero cut.positiveThree)
    (Fiber.affineEdgePoint (labels := labels) 1 2 (by decide) (by decide) values
      cut.negativeOne cut.positiveTwo)
    (Fiber.affineEdgePoint (labels := labels) 1 3 (by decide) (by decide) values
      cut.negativeOne cut.positiveThree)

set_option genInjectivity false in
/-- Matched masses sent from one negative vertex to the two positive vertices. -/
private structure MassRow where
  /-- Mass sent to the first positive vertex. -/
  first : Rational
  /-- Mass sent to the second positive vertex. -/
  second : Rational

set_option genInjectivity false in
/-- A match of the two original negative masses to the two original positive masses. -/
private structure Match (n₀ n₁ p₀ p₁ : Rational) where
  /-- Matched masses leaving the first negative vertex. -/
  firstRow : MassRow
  /-- Matched masses leaving the second negative vertex. -/
  secondRow : MassRow
  /-- The four matched masses are nonnegative. -/
  nonnegative : 0 ≤ firstRow.first ∧ 0 ≤ firstRow.second ∧ 0 ≤ secondRow.first ∧ 0 ≤ secondRow.second
  /-- The row and column sums recover the four supplied masses. -/
  margins : firstRow.first + firstRow.second = n₀ ∧ secondRow.first + secondRow.second = n₁ ∧
    firstRow.first + secondRow.first = p₀ ∧ firstRow.second + secondRow.second = p₁
  /-- One of the two off-diagonal entries is zero. -/
  triangle : firstRow.second = 0 ∨ secondRow.first = 0

/-- Mass on the first negative to first positive crossing. -/
private abbrev Match.m₀₀ {n₀ n₁ p₀ p₁ : Rational} (matched : Match n₀ n₁ p₀ p₁) : Rational :=
  matched.firstRow.first

/-- Mass on the first negative to second positive crossing. -/
private abbrev Match.m₀₁ {n₀ n₁ p₀ p₁ : Rational} (matched : Match n₀ n₁ p₀ p₁) : Rational :=
  matched.firstRow.second

/-- Mass on the second negative to first positive crossing. -/
private abbrev Match.m₁₀ {n₀ n₁ p₀ p₁ : Rational} (matched : Match n₀ n₁ p₀ p₁) : Rational :=
  matched.secondRow.first

/-- Mass on the second negative to second positive crossing. -/
private abbrev Match.m₁₁ {n₀ n₁ p₀ p₁ : Rational} (matched : Match n₀ n₁ p₀ p₁) : Rational :=
  matched.secondRow.second

/-- Match the first pair up to their minimum, then match the three remaining pairs. -/
private def matchMass {n₀ n₁ p₀ p₁ : Rational}
    (nn₀ : 0 ≤ n₀) (nn₁ : 0 ≤ n₁) (np₀ : 0 ≤ p₀) (np₁ : 0 ≤ p₁)
    (balance : n₀ + n₁ = p₀ + p₁) : Match n₀ n₁ p₀ p₁ :=
  if smaller : n₀ ≤ p₀ then
    ⟨⟨n₀, 0⟩, ⟨p₀ - n₀, p₁⟩, ⟨nn₀, Basic.le_refl _, Arithmetic.sub_nonneg_direct smaller, np₁⟩,
      ⟨add_zero _, by
        calc
          _ = (p₀ + p₁) - n₀ := by ring1
          _ = (n₀ + n₁) - n₀ := congrArg (fun value : Rational => value - n₀) balance.symm
          _ = _ := by ring1,
        by ring1, zero_add _⟩, Or.inl rfl⟩
  else
    have larger := (Arithmetic.lt_of_not_ge_direct smaller).le
    ⟨⟨p₀, n₀ - p₀⟩, ⟨0, n₁⟩, ⟨np₀, Arithmetic.sub_nonneg_direct larger, Basic.le_refl _, nn₁⟩,
      ⟨by ring1, zero_add _, add_zero _, by
        calc
          _ = (n₀ + n₁) - p₀ := by ring1
          _ = (p₀ + p₁) - p₀ := congrArg (fun value : Rational => value - p₀) balance
          _ = _ := by ring1⟩, Or.inr rfl⟩

/-- Convert a transported signed mass to its convex coefficient at the actual crossing. -/
private def coefficient (mass negative positive : Rational) : Rational :=
  mass / negative + mass / positive

/-- The coefficient of the crossing is nonnegative for a nonnegative matched mass. -/
private theorem coefficient_nonnegative {mass negative positive : Rational}
    (massNonnegative : 0 ≤ mass) (negativePositive : 0 ≤ negative) (positivePositive : 0 ≤ positive) :
    0 ≤ coefficient mass negative positive := by
  have both := Arithmetic.add_le_add_direct (Field.div_nonneg_direct massNonnegative negativePositive)
    (Field.div_nonneg_direct massNonnegative positivePositive)
  rewrite [zero_add] at both
  exact both

/-- The two parts of a crossing coefficient return the original mass to its incident vertices. -/
private theorem coefficient_times {mass negative positive : Rational}
    (negativePositive : 0 < negative) (positivePositive : 0 < positive) :
    coefficient mass negative positive * (1 - negative / (positive + negative)) = mass / negative ∧
      coefficient mass negative positive * (negative / (positive + negative)) = mass / positive := by
  have gap : 0 < positive + negative := Arithmetic.add_pos_of_pos_of_nonneg_direct
    positivePositive negativePositive.le
  have cancelNegative := Fraction.Field.div_mul_cancel_of_ne mass negative negativePositive.ne'
  have cancelPositive := Fraction.Field.div_mul_cancel_of_ne mass positive positivePositive.ne'
  have cancelGap := Fraction.Field.div_mul_cancel_of_ne negative (positive + negative) gap.ne'
  constructor
  · apply Fraction.Field.mul_right_cancel_of_ne (c := positive + negative) gap.ne'
    calc
      _ = coefficient mass negative positive * ((positive + negative) -
          (negative / (positive + negative)) * (positive + negative)) := by ring1
      _ = (mass / negative + mass / positive) * positive := by
        rewrite [cancelGap, coefficient]
        ring1
      _ = (mass / negative) * positive + (mass / positive) * positive := by ring1
      _ = (mass / negative) * positive + (mass / negative) * negative := by
        rewrite [cancelPositive, cancelNegative]
        rfl
      _ = _ := by ring1
  · apply Fraction.Field.mul_right_cancel_of_ne (c := positive + negative) gap.ne'
    calc
      _ = coefficient mass negative positive * ((negative / (positive + negative)) *
          (positive + negative)) := by ring1
      _ = (mass / negative + mass / positive) * negative := by rewrite [cancelGap, coefficient]; rfl
      _ = (mass / negative) * negative + (mass / positive) * negative := by ring1
      _ = (mass / positive) * positive + (mass / positive) * negative := by
        rewrite [cancelPositive, cancelNegative]
        rfl
      _ = _ := by ring1

/-- A strictly negative vertex value gives a strictly positive signed magnitude. -/
private theorem magnitude_positive {value : Rational} (negative : value < 0) : 0 < -value := by
  have positive := Arithmetic.neg_lt_neg_direct negative
  rewrite [neg_zero] at positive
  exact positive

/-- A convex coefficient contributes only to its two original endpoints. -/
private theorem contribution {values : Fin 4 → Rational} (first last : Fin 4)
    (firstLabel : labels first = false) (lastLabel : labels last = true)
    (negative : values first < 0) (positive : 0 < values last) (mass : Rational) (index : Fin 4) :
    coefficient mass (-(values first)) (values last) *
      (Fiber.affineEdgePoint first last firstLabel lastLabel values negative positive).weight index =
        (if index = first then mass / -(values first) else 0) +
        (if index = last then mass / values last else 0) := by
  rewrite [Fiber.affineEdgePoint_weight]
  have gap : values last - values first = values last + -(values first) := by ring1
  rewrite [gap]
  let a := -(values first)
  let b := values last
  let scale := coefficient mass a b
  have parts := coefficient_times (mass := mass) (magnitude_positive negative) positive
  change scale * ((if index = first then 1 - a / (b + a) else 0) +
      (if index = last then a / (b + a) else 0)) = _
  rewrite [mul_add]
  have firstPart : scale * (if index = first then 1 - a / (b + a) else 0) =
      if index = first then mass / a else 0 := by
    by_cases selected : index = first
    · rewrite [ite_eq_left selected, ite_eq_left selected]
      exact parts.1
    · rewrite [ite_eq_right selected, ite_eq_right selected]
      exact mul_zero _
  have lastPart : scale * (if index = last then a / (b + a) else 0) =
      if index = last then mass / b else 0 := by
    by_cases selected : index = last
    · rewrite [ite_eq_left selected, ite_eq_left selected]
      exact parts.2
    · rewrite [ite_eq_right selected, ite_eq_right selected]
      exact mul_zero _
  rewrite [firstPart, lastPart]
  rfl

/-- The two amounts at one endpoint sum to its original barycentric weight after rescaling. -/
private theorem recover_mass {first last scale weight : Rational} (nonzero : scale ≠ 0)
    (margin : first + last = weight * scale) : first / scale + last / scale = weight := by
  apply Fraction.Field.mul_right_cancel_of_ne (c := scale) nonzero
  calc
    _ = (first / scale) * scale + (last / scale) * scale := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      exact margin

/-- Every tetrahedral index is one of its four displayed entries. -/
private theorem cases_four (index : Fin 4) : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
  Fin.cases (Or.inl rfl)
    (Fin.cases (Or.inr (Or.inl rfl))
      (Fin.cases (Or.inr (Or.inr (Or.inl rfl)))
        (Fin.cases (Or.inr (Or.inr (Or.inr rfl))) (fun impossible =>
          (Nat.not_lt_zero _ impossible.isLt).elim)))) index

/-- Identify the original tetrahedral endpoints of each section corner. -/
public def endpoints (crossing : Fin 4) : Fin 4 × Fin 4 :=
  four (0, 2) (0, 3) (1, 2) (1, 3) crossing

/-- Read the four actual section edges in their retained order. -/
public theorem endpoints_eq :
    endpoints 0 = (0, 2) ∧ endpoints 1 = (0, 3) ∧ endpoints 2 = (1, 2) ∧ endpoints 3 = (1, 3) :=
  ⟨(rfl), (rfl), (rfl), (rfl)⟩

/-- The two original ambient endpoints identify the quadrilateral corner. -/
public theorem endpoints_injective {a b : Fin 4}
    (starts : (endpoints a).1 = (endpoints b).1) (ends : (endpoints a).2 = (endpoints b).2) : a = b :=
  (by decide +kernel : ∀ a b : Fin 4, (endpoints a).1 = (endpoints b).1 → (endpoints a).2 = (endpoints b).2 →
    a = b) a b starts ends

/-- The starting vertex of every section edge has negative original value. -/
public theorem starting_negative {values : Fin 4 → Rational} (cut : Quadrilateral values)
    (crossing : Fin 4) : values (endpoints crossing).1 < 0 := by
  rcases cases_four crossing with rfl | rfl | rfl | rfl
  · exact cut.negativeZero
  · exact cut.negativeZero
  · exact cut.negativeOne
  · exact cut.negativeOne

/-- The ending vertex of every section edge has positive original value. -/
public theorem ending_positive {values : Fin 4 → Rational} (cut : Quadrilateral values)
    (crossing : Fin 4) : 0 < values (endpoints crossing).2 := by
  rcases cases_four crossing with rfl | rfl | rfl | rfl
  · exact cut.positiveTwo
  · exact cut.positiveThree
  · exact cut.positiveTwo
  · exact cut.positiveThree

/-- Each corner keeps the exact two barycentric weights of its original section edge. -/
public theorem corner_weight {values : Fin 4 → Rational} (cut : Quadrilateral values)
    (crossing index : Fin 4) :
    let edge := endpoints crossing
    let time := -(values edge.1) / (values edge.2 - values edge.1)
    (cut.corner crossing).weight index =
      (if index = edge.1 then (1 - time) else 0) + (if index = edge.2 then time else 0) := by
  rcases cases_four crossing with rfl | rfl | rfl | rfl
  · exact Fiber.affineEdgePoint_weight 0 2 (by decide : labels 0 = false) (by decide : labels 2 = true)
      values cut.negativeZero cut.positiveTwo index
  · exact Fiber.affineEdgePoint_weight 0 3 (by decide : labels 0 = false) (by decide : labels 3 = true)
      values cut.negativeZero cut.positiveThree index
  · exact Fiber.affineEdgePoint_weight 1 2 (by decide : labels 1 = false) (by decide : labels 2 = true)
      values cut.negativeOne cut.positiveTwo index
  · exact Fiber.affineEdgePoint_weight 1 3 (by decide : labels 1 = false) (by decide : labels 3 = true)
      values cut.negativeOne cut.positiveThree index

/-- Each generated corner lies on the original zero section. -/
public theorem corner_zero {values : Fin 4 → Rational} (cut : Quadrilateral values) (crossing : Fin 4) :
    (cut.corner crossing).affine values = 0 := by
  rcases cases_four crossing with rfl | rfl | rfl | rfl
  · exact Fiber.affineEdgePoint_eval 0 2 (by decide : labels 0 = false) (by decide : labels 2 = true)
      values cut.negativeZero cut.positiveTwo
  · exact Fiber.affineEdgePoint_eval 0 3 (by decide : labels 0 = false) (by decide : labels 3 = true)
      values cut.negativeZero cut.positiveThree
  · exact Fiber.affineEdgePoint_eval 1 2 (by decide : labels 1 = false) (by decide : labels 2 = true)
      values cut.negativeOne cut.positiveTwo
  · exact Fiber.affineEdgePoint_eval 1 3 (by decide : labels 1 = false) (by decide : labels 3 = true)
      values cut.negativeOne cut.positiveThree

/-- Read a convex combination of the four section corners in original tetrahedral coordinates. -/
public def point {values : Fin 4 → Rational} (cut : Quadrilateral values) (coordinates : Barycentric) :
    Barycentric where
  weight index := coordinates.affine (fun crossing => (cut.corner crossing).weight index)
  nonnegative index := weight_sum_nonnegative _ (fun crossing =>
    Arithmetic.mul_nonneg_direct (coordinates.nonnegative crossing) ((cut.corner crossing).nonnegative index))
  total := by
    change sumFin (fun index => sumFin (fun crossing => coordinates.weight crossing *
      (cut.corner crossing).weight index)) = 1
    rewrite [sumFin_swap]
    calc
      _ = sumFin coordinates.weight := by
        apply sumFin_congr
        intro crossing
        rewrite [sumFin_mul_left, (cut.corner crossing).total]
        exact mul_one _
      _ = _ := coordinates.total

/-- Every convex combination of generated section corners vanishes under the original interpolant. -/
public theorem point_zero {values : Fin 4 → Rational} (cut : Quadrilateral values) (coordinates : Barycentric) :
    (cut.point coordinates).affine values = 0 := by
  change sumFin (fun index =>
    sumFin (fun crossing => coordinates.weight crossing * (cut.corner crossing).weight index) *
      values index) = 0
  calc
    _ = sumFin (fun index => sumFin (fun crossing =>
        coordinates.weight crossing * ((cut.corner crossing).weight index * values index))) := by
      apply sumFin_congr
      intro index
      rewrite [← sumFin_mul_right]
      apply sumFin_congr
      intro crossing
      ring1
    _ = sumFin (fun crossing => sumFin (fun index =>
        coordinates.weight crossing * ((cut.corner crossing).weight index * values index))) :=
      sumFin_swap _
    _ = sumFin (fun _ : Fin 4 => (0 : Rational)) := by
      apply sumFin_congr
      intro crossing
      rewrite [sumFin_mul_left]
      change coordinates.weight crossing * (cut.corner crossing).affine values = 0
      rewrite [cut.corner_zero]
      exact mul_zero _
    _ = _ := sumFin_zero

/-- Convex coordinates in one of the two section triangles recover the original zero point.

The crossing order is zero-to-two, zero-to-three, one-to-two and
one-to-three. A zero weight at one or two places the point on one of the
two triangles with common diagonal zero-to-two through one-to-three.
-/
public abbrev Coordinates {values : Fin 4 → Rational} (cut : Quadrilateral values) (point : Barycentric) : Type :=
  { coordinates : Barycentric // (coordinates.weight 1 = 0 ∨ coordinates.weight 2 = 0) ∧
    ∀ index, coordinates.affine (fun crossing => (cut.corner crossing).weight index) = point.weight index }

/-- Find a section triangle and its convex coordinates for every zero of the original linear interpolant. -/
public def locate {values : Fin 4 → Rational} (cut : Quadrilateral values) (point : Barycentric)
    (zero : point.affine values = 0) : cut.Coordinates point := by
  let a := -(values 0)
  let b := -(values 1)
  let c := values 2
  let d := values 3
  have aPos := magnitude_positive cut.negativeZero
  have bPos := magnitude_positive cut.negativeOne
  have cPos := cut.positiveTwo
  have dPos := cut.positiveThree
  let n₀ := point.weight 0 * a
  let n₁ := point.weight 1 * b
  let p₀ := point.weight 2 * c
  let p₁ := point.weight 3 * d
  have balance : n₀ + n₁ = p₀ + p₁ := by
    change sumFin (fun index => point.weight index * values index) = 0 at zero
    rewrite [sum_four] at zero
    calc
      _ = (p₀ + p₁) -
          (point.weight 0 * values 0 + point.weight 1 * values 1 +
            point.weight 2 * values 2 + point.weight 3 * values 3) := by
        dsimp only [n₀, n₁, p₀, p₁, a, b, c, d]
        ring1
      _ = _ := by
        rewrite [zero]
        ring1
  let matched := matchMass
    (Arithmetic.mul_nonneg_direct (point.nonnegative 0) aPos.le)
    (Arithmetic.mul_nonneg_direct (point.nonnegative 1) bPos.le)
    (Arithmetic.mul_nonneg_direct (point.nonnegative 2) cPos.le)
    (Arithmetic.mul_nonneg_direct (point.nonnegative 3) dPos.le) balance
  let weights := four (coefficient matched.m₀₀ a c) (coefficient matched.m₀₁ a d)
    (coefficient matched.m₁₀ b c) (coefficient matched.m₁₁ b d)
  have nonnegative (index : Fin 4) : 0 ≤ weights index := by
    rcases cases_four index with rfl | rfl | rfl | rfl
    · exact coefficient_nonnegative matched.nonnegative.1 aPos.le cPos.le
    · exact coefficient_nonnegative matched.nonnegative.2.1 aPos.le dPos.le
    · exact coefficient_nonnegative matched.nonnegative.2.2.1 bPos.le cPos.le
    · exact coefficient_nonnegative matched.nonnegative.2.2.2 bPos.le dPos.le
  have recover (index : Fin 4) :
      sumFin (fun crossing => weights crossing * (cut.corner crossing).weight index) = point.weight index := by
    rewrite [sum_four]
    change coefficient matched.m₀₀ a c *
          (Fiber.affineEdgePoint 0 2 (by decide : labels 0 = false) (by decide : labels 2 = true)
            values cut.negativeZero cut.positiveTwo).weight index +
        coefficient matched.m₀₁ a d *
          (Fiber.affineEdgePoint 0 3 (by decide : labels 0 = false) (by decide : labels 3 = true)
            values cut.negativeZero cut.positiveThree).weight index +
        coefficient matched.m₁₀ b c *
          (Fiber.affineEdgePoint 1 2 (by decide : labels 1 = false) (by decide : labels 2 = true)
            values cut.negativeOne cut.positiveTwo).weight index +
        coefficient matched.m₁₁ b d *
          (Fiber.affineEdgePoint 1 3 (by decide : labels 1 = false) (by decide : labels 3 = true)
            values cut.negativeOne cut.positiveThree).weight index = _
    have first := contribution 0 2 (by decide : labels 0 = false) (by decide : labels 2 = true)
      cut.negativeZero cut.positiveTwo matched.m₀₀ index
    have second := contribution 0 3 (by decide : labels 0 = false) (by decide : labels 3 = true)
      cut.negativeZero cut.positiveThree matched.m₀₁ index
    have third := contribution 1 2 (by decide : labels 1 = false) (by decide : labels 2 = true)
      cut.negativeOne cut.positiveTwo matched.m₁₀ index
    have last := contribution 1 3 (by decide : labels 1 = false) (by decide : labels 3 = true)
      cut.negativeOne cut.positiveThree matched.m₁₁ index
    rewrite [first, second, third, last]
    rcases cases_four index with rfl | rfl | rfl | rfl
    · change matched.m₀₀ / a + 0 + (matched.m₀₁ / a + 0) + (0 + 0) + (0 + 0) = _
      calc
        _ = matched.m₀₀ / a + matched.m₀₁ / a := by ring1
        _ = _ := recover_mass aPos.ne' matched.margins.1
    · change (0 + 0) + (0 + 0) + (matched.m₁₀ / b + 0) + (matched.m₁₁ / b + 0) = _
      calc
        _ = matched.m₁₀ / b + matched.m₁₁ / b := by ring1
        _ = _ := recover_mass bPos.ne' matched.margins.2.1
    · change (0 + matched.m₀₀ / c) + (0 + 0) + (0 + matched.m₁₀ / c) + (0 + 0) = _
      calc
        _ = matched.m₀₀ / c + matched.m₁₀ / c := by ring1
        _ = _ := recover_mass cPos.ne' matched.margins.2.2.1
    · change (0 + 0) + (0 + matched.m₀₁ / d) + (0 + 0) + (0 + matched.m₁₁ / d) = _
      calc
        _ = matched.m₀₁ / d + matched.m₁₁ / d := by ring1
        _ = _ := recover_mass dPos.ne' matched.margins.2.2.2
  have total : sumFin weights = 1 := by
    calc
      _ = sumFin (fun crossing => weights crossing * sumFin (cut.corner crossing).weight) := by
        apply sumFin_congr
        intro crossing
        rewrite [(cut.corner crossing).total]
        exact (mul_one _).symm
      _ = sumFin (fun crossing => sumFin (fun index => weights crossing * (cut.corner crossing).weight index)) :=
        sumFin_congr (fun _ => (sumFin_mul_left _ _).symm)
      _ = sumFin (fun index => sumFin (fun crossing => weights crossing * (cut.corner crossing).weight index)) :=
        sumFin_swap _
      _ = sumFin point.weight := sumFin_congr recover
      _ = _ := point.total
  have choose : weights 1 = 0 ∨ weights 2 = 0 := by
    rcases matched.triangle with left | right
    · apply Or.inl
      change coefficient matched.firstRow.second a d = 0
      rewrite [left, coefficient, Fraction.Field.zero_div_direct, Fraction.Field.zero_div_direct]
      exact zero_add _
    · apply Or.inr
      change coefficient matched.secondRow.first b c = 0
      rewrite [right, coefficient, Fraction.Field.zero_div_direct, Fraction.Field.zero_div_direct]
      exact zero_add _
  exact ⟨⟨weights, nonnegative, total⟩, choose, recover⟩

/-- The located section coordinates read back every original tetrahedral weight. -/
public theorem locate_point {values : Fin 4 → Rational} (cut : Quadrilateral values) (original : Barycentric)
    (zero : original.affine values = 0) (index : Fin 4) :
    (cut.point (cut.locate original zero).val).weight index = original.weight index :=
  (cut.locate original zero).property.2 index

/-- Each original crossing has strictly positive mass at both incident vertices. -/
private theorem corner_incident_pos {values : Fin 4 → Rational} (cut : Quadrilateral values) (crossing : Fin 4) :
    0 < (cut.corner crossing).weight (endpoints crossing).1 ∧
      0 < (cut.corner crossing).weight (endpoints crossing).2 := by
  let edge := endpoints crossing
  have negative := cut.starting_negative crossing
  have positive := cut.ending_positive crossing
  have different : edge.1 ≠ edge.2 := fun same => negative.2 ((congrArg values same).symm ▸ positive.le)
  let signs := fun index : Fin 4 => decide (index = edge.2)
  have first : signs edge.1 = false := decide_eq_false different
  have last : signs edge.2 = true := decide_eq_true rfl
  let fiber := Fiber.ofEdge edge.1 edge.2 first last
  have reads := Fiber.ofEdge_affine edge.1 edge.2 first last values
  have time := fiber.affineZero_inside values (reads.1.symm ▸ negative) (reads.2.symm ▸ positive)
  change 0 < -(fiber.first.affine values) / (fiber.last.affine values - fiber.first.affine values) ∧
    -(fiber.first.affine values) / (fiber.last.affine values - fiber.first.affine values) < 1 at time
  rw [reads.1, reads.2] at time
  constructor
  · rw [cut.corner_weight, ite_eq_left rfl, ite_eq_right different, add_zero]
    exact Arithmetic.sub_pos_direct time.2
  · rw [cut.corner_weight, ite_eq_left rfl, ite_eq_right different.symm, zero_add]
    exact time.1

/-- A crossing carries zero mass at the other original vertices. -/
private theorem corner_outside_zero {values : Fin 4 → Rational} (cut : Quadrilateral values)
    (crossing vertex : Fin 4) (first : vertex ≠ (endpoints crossing).1) (last : vertex ≠ (endpoints crossing).2) :
    (cut.corner crossing).weight vertex = 0 := by
  rw [cut.corner_weight, ite_eq_right first, ite_eq_right last, add_zero]

/-- The original corner bank reads each tetrahedron weight from its two incident section corners. -/
private theorem point_margins {values : Fin 4 → Rational} (cut : Quadrilateral values) (weights : Barycentric) :
    let read (corner vertex : Fin 4) := weights.weight corner * (cut.corner corner).weight vertex
    (cut.point weights).weight 0 = read 0 0 + read 1 0 ∧
    (cut.point weights).weight 1 = read 2 1 + read 3 1 ∧
    (cut.point weights).weight 2 = read 0 2 + read 2 2 ∧
    (cut.point weights).weight 3 = read 1 3 + read 3 3 := by
  let read (corner vertex : Fin 4) := weights.weight corner * (cut.corner corner).weight vertex
  constructor
  · change sumFin (fun corner => read corner 0) = _
    dsimp only [read]
    rw [sum_four, cut.corner_outside_zero 2 0 (by decide) (by decide),
      cut.corner_outside_zero 3 0 (by decide) (by decide), mul_zero, mul_zero, add_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · change sumFin (fun corner => read corner 1) = _
    dsimp only [read]
    rw [sum_four, cut.corner_outside_zero 0 1 (by decide) (by decide),
      cut.corner_outside_zero 1 1 (by decide) (by decide), mul_zero, mul_zero, zero_add, zero_add]
  · change sumFin (fun corner => read corner 2) = _
    dsimp only [read]
    rw [sum_four, cut.corner_outside_zero 1 2 (by decide) (by decide),
      cut.corner_outside_zero 3 2 (by decide) (by decide), mul_zero, mul_zero, add_zero, add_zero]
  · change sumFin (fun corner => read corner 3) = _
    dsimp only [read]
    rw [sum_four, cut.corner_outside_zero 0 3 (by decide) (by decide),
      cut.corner_outside_zero 2 3 (by decide) (by decide), mul_zero, mul_zero, zero_add, add_zero]

/-- Convex quadrilateral coordinates with one omitted off-diagonal corner are unique at the same point.

The original endpoint mass sums bound the coefficient of crossing zero
in both directions. Equality of that coefficient and strict positivity
of the incident corner weights recover the three remaining coefficients.
-/
public theorem coordinates_weight_eq {values : Fin 4 → Rational} (cut : Quadrilateral values)
    {first last : Barycentric} (a : cut.Coordinates first) (b : cut.Coordinates last)
    (same : ∀ index, first.weight index = last.weight index) (index : Fin 4) :
    a.val.weight index = b.val.weight index := by
  let read (row : Barycentric) (corner vertex : Fin 4) := row.weight corner * (cut.corner corner).weight vertex
  have coord (slot : Fin 4) : (cut.point a.val).weight slot = (cut.point b.val).weight slot :=
    (a.property.2 slot).trans ((same slot).trans (b.property.2 slot).symm)
  have firstRow := (cut.point_margins a.val).1.symm.trans ((coord 0).trans (cut.point_margins b.val).1)
  have secondRow := (cut.point_margins a.val).2.1.symm.trans ((coord 1).trans (cut.point_margins b.val).2.1)
  have firstColumn := (cut.point_margins a.val).2.2.1.symm.trans ((coord 2).trans (cut.point_margins b.val).2.2.1)
  have headBound (left right : Barycentric)
      (leftZero : left.weight 1 = 0 ∨ left.weight 2 = 0)
      (rows : read left 0 0 + read left 1 0 = read right 0 0 + read right 1 0)
      (columns : read left 0 2 + read left 2 2 = read right 0 2 + read right 2 2) :
      right.weight 0 ≤ left.weight 0 := by
    have compare (corner vertex : Fin 4) (zero : left.weight corner = 0)
        (same : read left 0 vertex + read left corner vertex = read right 0 vertex + read right corner vertex)
        (positive : 0 < (cut.corner 0).weight vertex) : right.weight 0 ≤ left.weight 0 := by
      apply Arithmetic.le_of_mul_le_mul_right_direct _ positive
      change read right 0 vertex ≤ read left 0 vertex
      have weak := Arithmetic.mul_nonneg_direct (right.nonnegative corner) ((cut.corner corner).nonnegative vertex)
      have added := Arithmetic.add_le_add_direct (le_rfl : read right 0 vertex ≤ read right 0 vertex) weak
      rw [add_zero] at added
      have dropped : read left corner vertex = 0 := (congrArg (fun value => value * (cut.corner corner).weight vertex)
        zero).trans (zero_mul _)
      rw [dropped, add_zero] at same
      exact added.trans_eq same.symm
    exact leftZero.elim
      (fun omitted => compare 1 0 omitted rows (cut.corner_incident_pos 0).1)
      (fun omitted => compare 2 2 omitted columns (cut.corner_incident_pos 0).2)
  have zero_eq := Basic.le_antisymm _ _ (headBound b.val a.val b.property.1 firstRow.symm firstColumn.symm)
    (headBound a.val b.val a.property.1 firstRow firstColumn)
  have read_eq (corner vertex : Fin 4) (eq : a.val.weight corner = b.val.weight corner) :
      read a.val corner vertex = read b.val corner vertex :=
    congrArg (fun coefficient => coefficient * (cut.corner corner).weight vertex) eq
  have cancel (corner vertex : Fin 4) (strict : 0 < (cut.corner corner).weight vertex)
      (eq : read a.val corner vertex = read b.val corner vertex) : a.val.weight corner = b.val.weight corner :=
    Fraction.Field.mul_right_cancel_of_ne strict.ne' eq
  have cancel_add {common left right : Rational} (same : common + left = common + right) : left = right := by
    calc
      _ = (common + left) - common := by ring1
      _ = (common + right) - common := congrArg (fun value => value - common) same
      _ = _ := by ring1
  have one_eq := cancel 1 0 (cut.corner_incident_pos 1).1
    (cancel_add ((congrArg (fun term => term + read a.val 1 0) (read_eq 0 0 zero_eq)).symm.trans firstRow))
  have two_eq := cancel 2 2 (cut.corner_incident_pos 2).2
    (cancel_add ((congrArg (fun term => term + read a.val 2 2) (read_eq 0 2 zero_eq)).symm.trans firstColumn))
  have three_eq := cancel 3 1 (cut.corner_incident_pos 3).1
    (cancel_add ((congrArg (fun term => term + read a.val 3 1) (read_eq 2 1 two_eq)).symm.trans secondRow))
  rcases cases_four index with rfl | rfl | rfl | rfl
  · exact zero_eq
  · exact one_eq
  · exact two_eq
  · exact three_eq

/-- The finite quadrilateral locator inverts every convex row admitted by the chosen diagonal. -/
public theorem locate_weight_eq {values : Fin 4 → Rational} (cut : Quadrilateral values)
    (point : Barycentric) (zero : point.affine values = 0) (coordinates : cut.Coordinates point) (index : Fin 4) :
    (cut.locate point zero).val.weight index = coordinates.val.weight index :=
  cut.coordinates_weight_eq (cut.locate point zero) coordinates (fun _ => rfl) index

end Quadrilateral

end Purelib.Geometry.Space.Tetrahedron
