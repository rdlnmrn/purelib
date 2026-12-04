module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.Ring.Normalization
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact support of affine zeros at original tetrahedral vertices and edges -/

namespace Purelib.Geometry.Space.Tetrahedron.Barycentric

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (entry_le_sumFin weight_sum_nonnegative)
open Purelib.Algebra.Ring
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- The positively signed contribution of this original vertex to the affine value. -/
@[expose] public def positivePart (point : Barycentric) (values : Fin 4 → Rational) (index : Fin 4) : Rational :=
  if 0 < values index then point.weight index * values index else 0

/-- The magnitude of the negatively signed contribution of this original vertex. -/
@[expose] public def negativePart (point : Barycentric) (values : Fin 4 → Rational) (index : Fin 4) : Rational :=
  if values index < 0 then point.weight index * (-values index) else 0

/-- Each original positive contribution is nonnegative. -/
private theorem positivePart_nonnegative (point : Barycentric) (values : Fin 4 → Rational) (index : Fin 4) :
    0 ≤ point.positivePart values index := by
  unfold positivePart
  split
  · rename_i positive
    exact Arithmetic.mul_nonneg_direct (point.nonnegative index) positive.le
  · exact le_refl _

/-- Each original negative contribution has nonnegative magnitude. -/
private theorem negativePart_nonnegative (point : Barycentric) (values : Fin 4 → Rational) (index : Fin 4) :
    0 ≤ point.negativePart values index := by
  unfold negativePart
  split
  · rename_i negative
    have positive := Arithmetic.neg_lt_neg_direct negative
    rw [neg_zero] at positive
    exact Arithmetic.mul_nonneg_direct (point.nonnegative index) positive.le
  · exact le_refl _

/-- Read zero between the two constructive strict sign tests. -/
private theorem sign_cases (value : Rational) : value < 0 ∨ value = 0 ∨ 0 < value := by
  if negative : value < 0 then exact .inl negative
  else if positive : 0 < value then exact .inr (.inr positive)
  else exact .inr (.inl (Basic.le_antisymm value 0
    (Arithmetic.le_of_not_gt_direct positive) (Arithmetic.le_of_not_gt_direct negative)))

/-- The two unsigned totals differ by the entire actual affine value. -/
public theorem signedParts_read (point : Barycentric) (values : Fin 4 → Rational) :
    sumFin (point.positivePart values) - sumFin (point.negativePart values) = point.affine values := by
  rw [← sumFin_sub]
  apply sumFin_congr
  intro index
  unfold positivePart negativePart
  rcases sign_cases (values index) with negative | zero | positive
  · rw [ite_eq_right (fun positive => negative.2 positive.1), ite_eq_left negative, mul_neg, zero_sub, neg_neg]
  · have notPositive : ¬ 0 < values index := fun bad => bad.2 (zero.symm ▸ Basic.le_refl 0)
    have notNegative : ¬ values index < 0 := fun bad => bad.2 (zero.symm ▸ Basic.le_refl 0)
    rw [ite_eq_right notPositive, ite_eq_right notNegative, zero, Normalization.sub_zero, mul_zero]
  · rw [ite_eq_left positive, ite_eq_right (fun negative => positive.2 negative.1), Normalization.sub_zero]

set_option genInjectivity false in
/-- Exact matching of the signed magnitudes of the original affine zero.

The same original row index supplies the negative vertex and the same
column index supplies the positive vertex. Marginal equalities recover
every original weighted signed contribution from this finite table.
-/
public structure SignedMassMatch (point : Barycentric) (values : Fin 4 → Rational) where
  /-- Nonnegative mass assigned to each original ordered index pair. -/
  mass : Fin 4 → Fin 4 → Rational
  /-- Every exact retained paired amount is nonnegative. -/
  nonnegative : ∀ first last, 0 ≤ mass first last
  /-- Each row accounts for exactly the negatively signed original amount. -/
  row : ∀ first, sumFin (mass first) = point.negativePart values first
  /-- Each column accounts for exactly the positively signed original amount. -/
  column : ∀ last, sumFin (fun first => mass first last) = point.positivePart values last

namespace SignedMassMatch

variable {point : Barycentric} {values : Fin 4 → Rational}

/-- A nonnegative amount with zero original negative margin must vanish. -/
public theorem mass_zero_of_not_negative (saved : SignedMassMatch point values) (first last : Fin 4)
    (off : ¬ values first < 0) : saved.mass first last = 0 := by
  apply Basic.le_antisymm _ _
  · have bound := entry_le_sumFin (saved.mass first) (saved.nonnegative first) last
    rw [saved.row, negativePart, ite_eq_right off] at bound
    exact bound
  · exact saved.nonnegative first last

/-- A nonnegative amount with zero original positive margin must vanish. -/
public theorem mass_zero_of_not_positive (saved : SignedMassMatch point values) (first last : Fin 4)
    (off : ¬ 0 < values last) : saved.mass first last = 0 := by
  apply Basic.le_antisymm _ _
  · have bound := entry_le_sumFin (fun first => saved.mass first last) (fun first => saved.nonnegative first last) first
    rw [saved.column, positivePart, ite_eq_right off] at bound
    exact bound
  · exact saved.nonnegative first last

/-- Match each pair proportionally to its two original signed magnitudes.

At zero total all entries and both margins are zero. At nonzero total,
the matching divides the product of two original magnitudes by their
common summed magnitude.
-/
public def build (point : Barycentric) (values : Fin 4 → Rational) (zero : point.affine values = 0) :
    SignedMassMatch point values := by
  let negative := point.negativePart values
  let positive := point.positivePart values
  let total := sumFin positive
  have balance : sumFin negative = total := by
    have reads := (point.signedParts_read values).trans zero
    change total - sumFin negative = 0 at reads
    calc
      sumFin negative = (total - (total - sumFin negative)) := by ring1
      _ = total := by rw [reads, Normalization.sub_zero]
  if empty : total = 0 then
    have gone (family : Fin 4 → Rational) (bounded : ∀ i, 0 ≤ family i) (sum : sumFin family = 0)
        (index : Fin 4) : family index = 0 := by
      have bound := entry_le_sumFin family bounded index
      rw [sum] at bound
      exact Basic.le_antisymm _ _ bound (bounded index)
    exact ⟨fun _ _ => 0, fun _ _ => le_refl _,
      fun first => sumFin_zero.trans (gone negative (point.negativePart_nonnegative values)
        (balance.trans empty) first).symm,
      fun last => sumFin_zero.trans (gone positive (point.positivePart_nonnegative values) empty last).symm⟩
  else
    let inverse := total⁻¹
    let mass (first last : Fin 4) := negative first * positive last * inverse
    have nonnegative : 0 ≤ total := weight_sum_nonnegative _ (point.positivePart_nonnegative values)
    refine ⟨mass, ?_, ?_, ?_⟩
    · intro first last
      exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (point.negativePart_nonnegative values first)
        (point.positivePart_nonnegative values last)) nonnegative
    · intro first
      change sumFin (fun last => (negative first * positive last) * total⁻¹) = negative first
      rw [sumFin_mul_right, sumFin_mul_left]
      change (negative first * total) * total⁻¹ = negative first
      rw [mul_assoc, Fraction.Field.mul_inv_cancel _ empty, mul_one]
    · intro last
      change sumFin (fun first => (negative first * positive last) * total⁻¹) = positive last
      rw [sumFin_mul_right, sumFin_mul_right, balance]
      rw [mul_comm total, mul_assoc, Fraction.Field.mul_inv_cancel _ empty, mul_one]

end SignedMassMatch

/-- The zero-section vertex on an original strict crossing, retaining both signed endpoint tests. -/
private def edgeRoot (values : Fin 4 → Rational) (first last : Fin 4)
    (negative : values first < 0) (positive : 0 < values last) : Barycentric :=
  let labels (index : Fin 4) := decide (0 < values index)
  Fiber.affineEdgePoint first last
    (labels := labels) (decide_eq_false fun impossible => negative.2 impossible.1)
    (decide_eq_true positive) values negative positive

/-- The strict root gives exactly the original two edge weights. -/
private theorem edgeRoot_weight (values : Fin 4 → Rational) (first last : Fin 4)
    (negative : values first < 0) (positive : 0 < values last) (index : Fin 4) :
    let time := -(values first) / (values last - values first)
    (edgeRoot values first last negative positive).weight index =
      (if index = first then 1 - time else 0) + (if index = last then time else 0) := by
  unfold edgeRoot
  exact Fiber.affineEdgePoint_weight first last _ _ values negative positive index

/-- The two positive endpoint magnitudes turn a matched moment into an edge coefficient. -/
private def edgeCoefficient (amount negative positive : Rational) : Rational :=
  amount / negative + amount / positive

/-- Each part of an edge coefficient recovers the original amount at its endpoint. -/
private theorem edgeCoefficient_mul {amount negative positive : Rational}
    (firstPositive : 0 < negative) (lastPositive : 0 < positive) :
    let clock := negative / (positive + negative)
    edgeCoefficient amount negative positive * (1 - clock) = amount / negative ∧
      edgeCoefficient amount negative positive * clock = amount / positive := by
  let gap := positive + negative
  let coefficient := edgeCoefficient amount negative positive
  have gapPositive : 0 < gap := Arithmetic.add_pos_of_pos_of_nonneg_direct lastPositive firstPositive.le
  have first := Fraction.Field.div_mul_cancel_of_ne amount negative firstPositive.ne'
  have last := Fraction.Field.div_mul_cancel_of_ne amount positive lastPositive.ne'
  have clock := Fraction.Field.div_mul_cancel_of_ne negative gap gapPositive.ne'
  change coefficient * (1 - negative / gap) = amount / negative ∧
    coefficient * (negative / gap) = amount / positive
  constructor
  · apply Fraction.Field.mul_right_cancel_of_ne gapPositive.ne'
    calc
      _ = coefficient * (gap - (negative / gap) * gap) := by ring1
      _ = coefficient * positive := by rw [clock]; dsimp only [gap]; ring1
      _ = (amount / negative) * positive + (amount / positive) * positive := by
        dsimp only [coefficient, edgeCoefficient]
        ring1
      _ = (amount / negative) * positive + (amount / negative) * negative := by rw [last, first]
      _ = _ := by dsimp only [gap]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne gapPositive.ne'
    calc
      _ = coefficient * ((negative / gap) * gap) := by ring1
      _ = (amount / negative) * negative + (amount / positive) * negative := by
        rw [clock]
        dsimp only [coefficient, edgeCoefficient]
        ring1
      _ = (amount / positive) * positive + (amount / positive) * negative := by rw [first, last]
      _ = _ := by dsimp only [gap]; ring1

set_option genInjectivity false in
/-- A prospective vertex token stores the actual tetrahedral point and its checked convex coefficient.

An unoccupied token has coefficient zero. Occupied original vertex tokens
are zero vertices, and occupied edge tokens are genuine strict crossings.
-/
public structure ZeroToken (values : Fin 4 → Rational) where
  /-- The selected barycentric point. -/
  point : Barycentric
  /-- Its actual convex coefficient, or zero for an unused token. -/
  coefficient : Rational
  /-- Its contribution never has negative weight. -/
  nonnegative : 0 ≤ coefficient
  /-- Every token with a nonzero coefficient is an original affine zero. -/
  supported : coefficient ≠ 0 → point.affine values = 0

/-- The original vertex keeps exactly its coordinate when that vertex is at level zero. -/
private def vertexToken (point : Barycentric) (values : Fin 4 → Rational) (index : Fin 4) :
    ZeroToken values :=
  if zero : values index = 0 then
    ⟨vertex index, point.weight index, point.nonnegative index, fun _ => (vertex_affine index values).trans zero⟩
  else ⟨vertex index, 0, le_refl _, fun nonzero => (nonzero rfl).elim⟩

/-- A strictly negative to positive original pair keeps its actual edge root. -/
private def edgeToken {point : Barycentric} {values : Fin 4 → Rational}
    (saved : SignedMassMatch point values) (first last : Fin 4) : ZeroToken values := by
  if sign : values first < 0 ∧ 0 < values last then
    let amount := saved.mass first last
    have firstPositive := Arithmetic.neg_lt_neg_direct sign.1
    rw [neg_zero] at firstPositive
    refine ⟨edgeRoot values first last sign.1 sign.2, edgeCoefficient amount (-values first) (values last), ?_, ?_⟩
    · exact add_nonneg (Field.div_nonneg_direct (saved.nonnegative first last) firstPositive.le)
        (Field.div_nonneg_direct (saved.nonnegative first last) sign.2.le)
    · intro _
      unfold edgeRoot
      exact Fiber.affineEdgePoint_eval _ _ _ _ values sign.1 sign.2
  else
    exact ⟨vertex first, 0, le_refl _, fun nonzero => (nonzero rfl).elim⟩

/-- An edge token pays the original incidence amounts at exactly its two endpoints. -/
private theorem edgeToken_read {point : Barycentric} {values : Fin 4 → Rational}
    (saved : SignedMassMatch point values) (first last index : Fin 4) :
    let token := edgeToken saved first last
    token.coefficient * token.point.weight index =
      (if index = first then saved.mass first last / (-values first) else 0) +
      (if index = last then saved.mass first last / values last else 0) := by
  unfold edgeToken
  by_cases signs : values first < 0 ∧ 0 < values last
  · rw [dite_eq_left signs]
    dsimp only
    rw [edgeRoot_weight]
    let amount := saved.mass first last
    have firstPositive := Arithmetic.neg_lt_neg_direct signs.1
    rw [neg_zero] at firstPositive
    have parts := edgeCoefficient_mul (amount := amount) firstPositive signs.2
    change edgeCoefficient amount (-values first) (values last) *
        ((if index = first then 1 - (-values first) / (values last - values first) else 0) +
          (if index = last then (-values first) / (values last - values first) else 0)) = _
    have gap : values last - values first = values last + (-values first) := by ring1
    rw [gap, mul_add]
    have distribute (atIndex : Fin 4) (term : Rational) :
        edgeCoefficient amount (-values first) (values last) * (if index = atIndex then term else 0) =
          if index = atIndex then edgeCoefficient amount (-values first) (values last) * term else 0 := by
      by_cases same : index = atIndex
      · rw [ite_eq_left same, ite_eq_left same]
      · rw [ite_eq_right same, ite_eq_right same, mul_zero]
    rw [distribute, distribute, parts.1, parts.2]
  · rw [dite_eq_right signs]
    dsimp only
    have none : saved.mass first last = 0 := by
      by_cases firstSign : values first < 0
      · exact saved.mass_zero_of_not_positive first last (fun positive => signs ⟨firstSign, positive⟩)
      · exact saved.mass_zero_of_not_negative first last firstSign
    rw [none, Fraction.Field.zero_div_direct, Fraction.Field.zero_div_direct, zero_mul]
    have unused (selected : Fin 4) : (if index = selected then (0 : Rational) else 0) = 0 := by
      by_cases same : index = selected
      · exact ite_eq_left same
      · exact ite_eq_right same
    rw [unused, unused, add_zero]

/-- A vertex token keeps the original weight at precisely its actual zero index. -/
private theorem vertexToken_read (point : Barycentric) (values : Fin 4 → Rational) (selected index : Fin 4) :
    let token := vertexToken point values selected
    token.coefficient * token.point.weight index =
      if index = selected then (if values selected = 0 then point.weight selected else 0) else 0 := by
  unfold vertexToken
  by_cases zero : values selected = 0
  · rw [dite_eq_left zero, ite_eq_left zero]
    dsimp only
    rw [vertex_weight]
    by_cases same : index = selected
    · rw [ite_eq_left same, ite_eq_left same, mul_one]
    · rw [ite_eq_right same, ite_eq_right same, mul_zero]
  · rw [dite_eq_right zero, ite_eq_right zero]
    dsimp only
    rw [zero_mul]
    by_cases same : index = selected
    · exact (ite_eq_left same).symm
    · exact (ite_eq_right same).symm

/-- A finite sum selecting one entry is unchanged when the index equality is written in reverse order. -/
private theorem sumFin_reversed_ite (index : Fin 4) (f : Fin 4 → Rational) :
    sumFin (fun selected => if index = selected then f selected else 0) = f index := by
  refine (sumFin_congr (right := fun selected => if selected = index then f selected else 0) fun selected => ?_).trans
    (sumFin_ite_eq index f)
  by_cases same : index = selected
  · cases same
    rw [ite_eq_left rfl]
  · rw [ite_eq_right same, ite_eq_right (fun opposite => same opposite.symm)]

/-- Summing endpoint payments in the fixed original row order retains each original incidence. -/
private theorem sumFin_incident (index : Fin 4) (f : Fin 4 → Fin 4 → Rational) :
    sumFin (fun first => sumFin (fun last => if index = first then f first last else 0)) =
      sumFin (f index) := by
  refine (sumFin_congr (right := fun first => if index = first then sumFin (f first) else 0)
    fun first => ?_).trans (sumFin_reversed_ite index fun first => sumFin (f first))
  by_cases same : index = first
  · rw [ite_eq_left same]
    exact sumFin_congr (fun _ => ite_eq_left same)
  · rw [ite_eq_right same]
    exact (sumFin_congr (fun _ => ite_eq_right same)).trans sumFin_zero

/-- The original two incident payments return each original signed amount after division by its magnitude. -/
private theorem edgeTokens_read {point : Barycentric} {values : Fin 4 → Rational}
    (saved : SignedMassMatch point values) (index : Fin 4) :
    sumFin (fun first => sumFin (fun last =>
      (edgeToken saved first last).coefficient * (edgeToken saved first last).point.weight index)) =
      point.negativePart values index / (-values index) + point.positivePart values index / values index := by
  let firstPart (first last : Fin 4) := if index = first then saved.mass first last / (-values first) else 0
  let lastPart (first last : Fin 4) := if index = last then saved.mass first last / values last else 0
  calc
    _ = sumFin (fun first => sumFin (fun last => firstPart first last + lastPart first last)) :=
      sumFin_congr (fun first => sumFin_congr (fun last => edgeToken_read saved first last index))
    _ = sumFin (fun first => sumFin (firstPart first)) + sumFin (fun first => sumFin (lastPart first)) := by
      rw [← sumFin_add]
      exact sumFin_congr (fun _ => sumFin_add _ _)
    _ = sumFin (fun last => saved.mass index last / (-values index)) +
        sumFin (fun first => saved.mass first index / values index) := by
      rw [sumFin_incident, sumFin_swap lastPart]
      exact congrArg (fun amount : Rational => sumFin (fun last => saved.mass index last / (-values index)) +
        amount) (sumFin_incident index (fun last first => saved.mass first last / values last))
    _ = _ := by
      change sumFin (fun last => saved.mass index last * (-values index)⁻¹) +
        sumFin (fun first => saved.mass first index * (values index)⁻¹) = _
      rw [sumFin_mul_right, sumFin_mul_right, saved.row, saved.column]
      rfl

/-- Adding the original zero-vertex payment to both incident signed payments gives the original weight. -/
private theorem point_weight_parts (point : Barycentric) (values : Fin 4 → Rational) (index : Fin 4) :
    (if values index = 0 then point.weight index else 0) +
      (point.negativePart values index / (-values index) + point.positivePart values index / values index) =
      point.weight index := by
  unfold negativePart positivePart
  rcases sign_cases (values index) with negative | zero | positive
  · have nonzero : values index ≠ 0 := fun same => negative.2 (same.symm ▸ Basic.le_refl 0)
    have nonpositive : ¬ 0 < values index := fun bad => negative.2 bad.1
    have magnitude := Arithmetic.neg_lt_neg_direct negative
    rw [neg_zero] at magnitude
    rw [ite_eq_right nonzero, ite_eq_left negative, ite_eq_right nonpositive,
      Fraction.Field.zero_div_direct, add_zero, zero_add]
    apply Fraction.Field.mul_right_cancel_of_ne magnitude.ne'
    exact Fraction.Field.div_mul_cancel_of_ne _ _ magnitude.ne'
  · have notPositive : ¬ 0 < values index := fun bad => bad.2 (zero.symm ▸ Basic.le_refl 0)
    have notNegative : ¬ values index < 0 := fun bad => bad.2 (zero.symm ▸ Basic.le_refl 0)
    rw [ite_eq_left zero, ite_eq_right notPositive, ite_eq_right notNegative,
      Fraction.Field.zero_div_direct, Fraction.Field.zero_div_direct, add_zero, add_zero]
  · have nonzero : values index ≠ 0 := fun same => positive.2 (same.symm ▸ Basic.le_refl 0)
    have nonnegative : ¬ values index < 0 := fun bad => positive.2 bad.1
    rw [ite_eq_right nonzero, ite_eq_left positive, ite_eq_right nonnegative,
      Fraction.Field.zero_div_direct, zero_add, zero_add]
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    exact Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'

set_option genInjectivity false in
/-- A finite original corner and edge bank recovers every original barycentric weight of an affine zero.

The original corner tokens only retain level-zero vertices. An ordered
edge token only contributes when its first endpoint is strictly negative
and its last endpoint strictly positive. Unused slots have coefficient zero.
-/
public structure ZeroCombination (point : Barycentric) (values : Fin 4 → Rational) where
  /-- The actual original corner tokens in the unchanged corner order. -/
  corners : Fin 4 → ZeroToken values
  /-- The actual original edge tokens in the negative-to-positive index order. -/
  edges : Fin 4 → Fin 4 → ZeroToken values
  /-- Each corner token retains the literal original index. -/
  corner_original : ∀ index, (corners index).point = vertex index
  /-- Every nonzero edge contribution retains its original strict crossing. -/
  edge_signs : ∀ first last, (edges first last).coefficient ≠ 0 → values first < 0 ∧ 0 < values last
  /-- A strict edge token reads the exact rational root weights on its two original vertex indices. -/
  edge_at : ∀ first last, values first < 0 → 0 < values last → ∀ index,
    let time := -(values first) / (values last - values first)
    (edges first last).point.weight index =
      (if index = first then 1 - time else 0) + (if index = last then time else 0)
  /-- The affine weights are exactly recovered in every original coordinate. -/
  reads : ∀ index,
    sumFin (fun selected => (corners selected).coefficient * (corners selected).point.weight index) +
      sumFin (fun first => sumFin (fun last =>
        (edges first last).coefficient * (edges first last).point.weight index)) = point.weight index

namespace ZeroCombination

variable {point : Barycentric} {values : Fin 4 → Rational}

/-- Each scalar affine coordinate is the exact same convex combination of the original zero points. -/
public theorem affine (saved : ZeroCombination point values) (read : Fin 4 → Rational) :
    point.affine read =
      sumFin (fun selected => (saved.corners selected).coefficient * (saved.corners selected).point.affine read) +
      sumFin (fun first => sumFin (fun last =>
        (saved.edges first last).coefficient * (saved.edges first last).point.affine read)) := by
  let coordinate (row : ZeroToken values) (index : Fin 4) := row.coefficient * row.point.weight index
  have token (row : ZeroToken values) :
      sumFin (fun index => coordinate row index * read index) = row.coefficient * row.point.affine read := by
    change sumFin (fun index => (row.coefficient * row.point.weight index) * read index) = _
    calc
      _ = sumFin (fun index => row.coefficient * (row.point.weight index * read index)) :=
        sumFin_congr (fun _ => mul_assoc _ _ _)
      _ = _ := sumFin_mul_left _ _
  calc
    _ = sumFin (fun index =>
        (sumFin (fun selected => coordinate (saved.corners selected) index) +
          sumFin (fun first => sumFin (fun last => coordinate (saved.edges first last) index))) * read index) :=
      sumFin_congr (fun index => congrArg (fun w : Rational => w * read index) (saved.reads index).symm)
    _ = sumFin (fun index => sumFin (fun selected => coordinate (saved.corners selected) index * read index)) +
        sumFin (fun index => sumFin (fun first => sumFin (fun last =>
          coordinate (saved.edges first last) index * read index))) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro index
      rw [add_mul, ← sumFin_mul_right, ← sumFin_mul_right]
      exact congrArg (fun edges : Rational =>
        sumFin (fun selected => coordinate (saved.corners selected) index * read index) + edges)
        (sumFin_congr (fun _ => (sumFin_mul_right _ _).symm))
    _ = sumFin (fun selected => sumFin (fun index => coordinate (saved.corners selected) index * read index)) +
        sumFin (fun first => sumFin (fun last => sumFin (fun index =>
          coordinate (saved.edges first last) index * read index))) := by
      rw [sumFin_swap (fun index selected => coordinate (saved.corners selected) index * read index),
        sumFin_swap (fun index first => sumFin (fun last =>
          coordinate (saved.edges first last) index * read index))]
      exact congrArg (fun edges : Rational =>
        sumFin (fun selected => sumFin (fun index => coordinate (saved.corners selected) index * read index)) +
          edges) (sumFin_congr (fun first => sumFin_swap (fun index last =>
            coordinate (saved.edges first last) index * read index)))
    _ = _ := congrArg₂ (fun a b : Rational => a + b)
      (sumFin_congr (fun selected => token (saved.corners selected)))
      (sumFin_congr (fun first => sumFin_congr (fun last => token (saved.edges first last))))

/-- Evaluating the constant one shows that all retained convex coefficients sum to one. -/
public theorem total (saved : ZeroCombination point values) :
    sumFin (fun index => (saved.corners index).coefficient) +
      sumFin (fun first => sumFin (fun last => (saved.edges first last).coefficient)) = 1 := by
  let constant (_ : Fin 4) := (1 : Rational)
  have reads (row : Barycentric) : row.affine constant = 1 :=
    (sumFin_congr (fun index => mul_one (row.weight index))).trans row.total
  refine (congrArg₂ (fun a b : Rational => a + b) ?_ ?_).trans
    ((saved.affine constant).symm.trans (reads point))
  · exact sumFin_congr fun index => by rw [reads, mul_one]
  · exact sumFin_congr fun first => sumFin_congr fun last => by rw [reads, mul_one]

/-- Conversely, the original convex representation certifies that the given point is an affine zero. -/
public theorem zero (saved : ZeroCombination point values) : point.affine values = 0 := by
  have token (row : ZeroToken values) : row.coefficient * row.point.affine values = 0 := by
    by_cases inactive : row.coefficient = 0
    · rw [inactive, zero_mul]
    · rw [row.supported inactive, mul_zero]
  rw [saved.affine values]
  have corners : sumFin (fun selected => (saved.corners selected).coefficient *
      (saved.corners selected).point.affine values) = 0 :=
    (sumFin_congr (fun selected => token (saved.corners selected))).trans sumFin_zero
  have edges : sumFin (fun first => sumFin (fun last =>
      (saved.edges first last).coefficient * (saved.edges first last).point.affine values)) = 0 :=
    (sumFin_congr (fun first =>
      (sumFin_congr (fun last => token (saved.edges first last))).trans sumFin_zero)).trans sumFin_zero
  rw [corners, edges, add_zero]

/-- Recover the complete original convex zero support even when an entire original vertex or edge is zero. -/
public def build (point : Barycentric) (values : Fin 4 → Rational) (zero : point.affine values = 0) :
    ZeroCombination point values := by
  let matching := SignedMassMatch.build point values zero
  refine ⟨vertexToken point values, edgeToken matching, ?_, ?_, ?_, ?_⟩
  · intro index
    unfold vertexToken
    by_cases selected : values index = 0
    · rw [dite_eq_left selected]
    · rw [dite_eq_right selected]
  · intro first last active
    unfold edgeToken at active
    by_cases signs : values first < 0 ∧ 0 < values last
    · exact signs
    · rw [dite_eq_right signs] at active
      exact (active rfl).elim
  · intro first last negative positive index
    unfold edgeToken
    rw [dite_eq_left (show values first < 0 ∧ 0 < values last from ⟨negative, positive⟩)]
    exact edgeRoot_weight values first last negative positive index
  · intro index
    calc
      _ = (if values index = 0 then point.weight index else 0) +
          (point.negativePart values index / (-values index) + point.positivePart values index / values index) :=
        congrArg₂ (fun a b : Rational => a + b)
          ((sumFin_congr (fun selected => vertexToken_read point values selected index)).trans
            (sumFin_reversed_ite index fun selected => if values selected = 0 then point.weight selected else 0))
          (edgeTokens_read matching index)
      _ = point.weight index := point_weight_parts point values index

end ZeroCombination
end Purelib.Geometry.Space.Tetrahedron.Barycentric
