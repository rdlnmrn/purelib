module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.Simplex
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Bracket
public import Purelib.Polynomial.Multivariate.Rational.Homogeneous
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original simplex coefficients along a tetrahedral fiber

The same original Bernstein rows are grouped by their degree on the
true face. The original fiber remains indexed by its actual sides and
its two original barycentric endpoints.
-/

namespace Purelib.Geometry.Surfaces.Implicit.FaceValueRange.Simplex

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetraFiber
open Purelib.Polynomial.Multivariate
open Sparse.CoefficientPartition (Checked Positive basisWeight_nonnegative scaled)

/-- Count the exponents belonging to the selected original variables. -/
private def degreeOn : {arity : Nat} → Monomial arity → (Fin arity → Bool) → Nat
  | 0, .nil, _ => 0
  | _ + 1, .cons exponent tail, labels =>
    (if labels 0 then exponent else 0) + degreeOn tail (fun axis => labels axis.succ)

/-- Complementary original exponents partition the original total degree. -/
private theorem degrees_add : {arity : Nat} → (monomial : Monomial arity) → (labels : Fin arity → Bool) →
    degreeOn monomial (fun axis => !labels axis) + degreeOn monomial labels = monomial.totalDegree
  | 0, .nil, _ => rfl
  | _ + 1, .cons exponent tail, labels => by
    have tailSum := degrees_add tail (fun axis => labels axis.succ)
    change ((if !labels 0 then exponent else 0) + _) + ((if labels 0 then exponent else 0) + _) =
      exponent + tail.totalDegree
    cases side : labels 0
    · change (exponent + _) + (0 + _) = _
      rw [Nat.zero_add, Nat.add_assoc, tailSum]
    · change (0 + _) + (exponent + _) = _
      rw [Nat.zero_add, Nat.add_left_comm, tailSum]

/-- Separate the two scalar factors in an original monomial reading. -/
private theorem eval_sides : {arity : Nat} → (monomial : Monomial arity) → (labels : Fin arity → Bool) →
    (point : Fin arity → Rational) → (first last : Rational) →
    monomial.eval (fun axis => (if labels axis then last else first) * point axis) =
      (first ^ degreeOn monomial (fun axis => !labels axis) * last ^ degreeOn monomial labels) *
        monomial.eval point
  | 0, .nil, _, _, first, last => by
    change (1 : Rational) = (first ^ 0 * last ^ 0) * 1
    rw [pow_zero, pow_zero, one_mul, one_mul]
  | _ + 1, .cons exponent tail, labels, point, first, last => by
    let tailLabels := fun axis => labels (Fin.succ axis)
    let tailPoint := fun axis => point (Fin.succ axis)
    change ((if labels 0 then last else first) * point 0) ^ exponent *
        tail.eval (fun axis => (if tailLabels axis then last else first) * tailPoint axis) =
      (first ^ ((if !labels 0 then exponent else 0) + degreeOn tail (fun axis => !tailLabels axis)) *
        last ^ ((if labels 0 then exponent else 0) + degreeOn tail tailLabels)) * (point 0 ^ exponent * _)
    rw [eval_sides tail tailLabels tailPoint first last]
    cases side : labels 0
    · rw [Bool.not_false, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
        ite_eq_left (rfl : true = true), Nat.zero_add, Fraction.Field.mul_pow_direct, pow_add]
      ring1
    · rw [Bool.not_true, ite_eq_left (rfl : true = true), ite_eq_left (rfl : true = true),
        ite_eq_right Bool.false_ne_true, Nat.zero_add, Fraction.Field.mul_pow_direct, pow_add]
      ring1

/-- The unscaled variable reading chooses the fiber endpoint belonging to that original vertex. -/
private def endpointWeights {labels : Fin 4 → Bool} (fiber : TetraFiber labels) (axis : Fin 4) : Rational :=
  if labels axis then fiber.last.weight axis else fiber.first.weight axis

/-- The time-scaled variable reads the original barycentric fiber at this clock. -/
private theorem weight_eq {labels : Fin 4 → Bool} (fiber : TetraFiber labels) (time : Rational)
    (below : 0 ≤ time) (above : time ≤ 1) (axis : Fin 4) :
    (fiber.atTime time below above).weight axis =
      (if labels axis then time else 1 - time) * endpointWeights fiber axis := by
  rw [fiber.atTime_weight]
  unfold endpointWeights
  cases side : labels axis
  · rw [fiber.last_off axis side, mul_zero, add_zero,
      ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  · rw [fiber.first_off axis side, mul_zero, zero_add, ite_eq_left rfl, ite_eq_left rfl]

/-- Extract the scalar contribution of one original row to its own fiber coefficient. -/
private def rowValue {labels : Fin 4 → Bool} (fiber : TetraFiber labels)
    (row : Term Rational 4 × Rational) : Rational :=
  (scaled row).eval (endpointWeights fiber)

/-- Accumulate the original coefficient rows whose total true-face degree is the supplied index. -/
private def grouped {labels : Fin 4 → Bool} (fiber : TetraFiber labels) (index : Nat) :
    List (Term Rational 4 × Rational) → Rational
  | [] => 0
  | row :: tail =>
    (if degreeOn row.1.monomial labels = index then rowValue fiber row else 0) + grouped fiber index tail

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}

/-- The actual fiber coefficients obtained by grouping the checked original simplex rows. -/
public def fiberCoefficients (tables : Tables equation box index)
    (saved : Checked tables.polynomial tables.basis) {labels : Fin 4 → Bool} (fiber : TetraFiber labels) :
    Fin (equation.totalDegree + 1) → Rational :=
  fun degree => grouped fiber degree.val saved.candidate.rows

/-- An original homogeneous monomial has no more true-face exponents than displayed exponents. -/
private theorem group_le {arity : Nat} (monomial : Monomial arity) (labels : Fin arity → Bool) :
    degreeOn monomial labels ≤ monomial.totalDegree := by
  rw [← degrees_add monomial labels]
  exact Nat.le_add_left _ _

/-- Rearrange the scalar factors of one coefficient row. -/
private theorem row_product (coefficient left right weight : Rational) :
    coefficient * (left * right * weight) = coefficient * weight * (right * left) := by
  ring1

/-- Evaluate one original row at its exact two complementary powers of the affine clock. -/
private theorem row_read {labels : Fin 4 → Bool} (fiber : TetraFiber labels) (row : Term Rational 4 × Rational)
    (degree : Nat) (homogeneous : row.1.monomial.totalDegree = degree)
    (time : Rational) (below : 0 ≤ time) (above : time ≤ 1) :
    (scaled row).eval (fiber.atTime time below above).weight =
      rowValue fiber row * (time ^ degreeOn row.1.monomial labels *
        (1 - time) ^ (degree - degreeOn row.1.monomial labels)) := by
  let monomial := row.1.monomial
  let falseDegree := degreeOn monomial (fun axis => !labels axis)
  let trueDegree := degreeOn monomial labels
  have merged : falseDegree + trueDegree = degree := (degrees_add monomial labels).trans homogeneous
  have complement : degree - trueDegree = falseDegree :=
    (congrArg (fun value => value - trueDegree) merged.symm).trans (Nat.add_sub_cancel _ _)
  have spatial := (monomial.eval_congr _ _ (weight_eq fiber time below above)).trans
    (eval_sides monomial labels (endpointWeights fiber) (1 - time) time)
  change (scaled row).coefficient * monomial.eval (fiber.atTime time below above).weight =
    (scaled row).coefficient * monomial.eval (endpointWeights fiber) *
      (time ^ trueDegree * (1 - time) ^ (degree - trueDegree))
  rw [spatial, complement]
  exact row_product _ _ _ _

/-- Reconstruct the original ordered row sum from its finite affine coefficient groups. -/
private theorem rows_read {labels : Fin 4 → Bool} (fiber : TetraFiber labels) (degree : Nat)
    (rows : List (Term Rational 4 × Rational))
    (homogeneous : ∀ row, row ∈ rows → row.1.monomial.totalDegree = degree)
    (time : Rational) (below : 0 ≤ time) (above : time ≤ 1) :
    Terms.eval (fiber.atTime time below above).weight (rows.map scaled) =
      sumFin (fun order : Fin (degree + 1) =>
        grouped fiber order.val rows * (time ^ order.val * (1 - time) ^ (degree - order.val))) := by
  let clockWeight := fun order : Fin (degree + 1) => time ^ order.val * (1 - time) ^ (degree - order.val)
  induction rows with
  | nil =>
    change (0 : Rational) = sumFin (fun order : Fin (degree + 1) => (0 : Rational) * clockWeight order)
    exact ((sumFin_congr fun _ => zero_mul _).trans sumFin_zero).symm
  | cons row tail ih =>
    have firstDegree := homogeneous row (.head _)
    let member : Fin (degree + 1) :=
      ⟨degreeOn row.1.monomial labels, Nat.lt_succ_of_le ((group_le row.1.monomial labels).trans_eq firstDegree)⟩
    let single := fun order : Fin (degree + 1) =>
      if order = member then rowValue fiber row * clockWeight order else 0
    let rest := fun order : Fin (degree + 1) => grouped fiber order.val tail * clockWeight order
    have contributions : sumFin (fun order : Fin (degree + 1) =>
        grouped fiber order.val (row :: tail) * clockWeight order) =
        rowValue fiber row * clockWeight member + sumFin rest := by
      calc
        _ = sumFin (fun order => single order + rest order) := by
          apply sumFin_congr
          intro order
          by_cases same : order = member
          · subst order
            change ((if degreeOn row.1.monomial labels = member.val then rowValue fiber row else 0) +
                grouped fiber member.val tail) * clockWeight member = single member + rest member
            rw [ite_eq_left rfl]
            dsimp only [single, rest]
            rw [ite_eq_left rfl, add_mul]
          · have different : degreeOn row.1.monomial labels ≠ order.val :=
              fun equal => same (Fin.ext equal.symm)
            change ((if degreeOn row.1.monomial labels = order.val then rowValue fiber row else 0) +
                grouped fiber order.val tail) * clockWeight order = single order + rest order
            rw [ite_eq_right different, zero_add]
            dsimp only [single, rest]
            rw [ite_eq_right same, zero_add]
        _ = _ := by
          rw [sumFin_add]
          exact congrArg (fun value => value + sumFin rest) (sumFin_ite_eq member _)
    change (scaled row).eval (fiber.atTime time below above).weight +
        Terms.eval (fiber.atTime time below above).weight (tail.map scaled) =
      sumFin (fun order : Fin (degree + 1) => grouped fiber order.val (row :: tail) * clockWeight order)
    rw [contributions, row_read fiber row degree firstDegree time below above,
      ih (fun entry entryMem => homogeneous entry (.tail _ entryMem))]

/-- The finite grouped coefficients reconstruct the original equation along its actual tetrahedral fiber.

All original rows must have the displayed homogeneous degree.
The two powers read the original affine clock throughout the closed
original fiber.
-/
public theorem restrict_eq_fiberCoefficients (tables : Tables equation box index)
    (saved : Checked tables.polynomial tables.basis)
    (homogeneous : ∀ row, row ∈ saved.candidate.rows → row.1.monomial.totalDegree = equation.totalDegree)
    {labels : Fin 4 → Bool} (fiber : TetraFiber labels) (time : Rational) (below : 0 ≤ time) (above : time ≤ 1) :
    fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time =
      sumFin (fun order => fiberCoefficients tables saved fiber order * time ^ order.val *
        (1 - time) ^ (equation.totalDegree - order.val)) := by
  let point := fiber.atTime time below above
  calc
    _ = spatialEval equation (point.position (box.tetrahedronVertices index)) :=
      fiber.restrict_atTime _ _ time below above
    _ = tables.polynomial.eval point.weight := (tables.polynomial_eq point).symm
    _ = _ := ((saved.evaluation point.weight).symm.trans
      (rows_read fiber equation.totalDegree saved.candidate.rows homogeneous time below above)).trans
      (sumFin_congr fun _ => (mul_assoc _ _ _).symm)

/-- The selected endpoint weights are nonnegative at all original vertices. -/
private theorem endpointWeights_nonnegative {labels : Fin 4 → Bool} (fiber : TetraFiber labels) (axis : Fin 4) :
    0 ≤ endpointWeights fiber axis := by
  unfold endpointWeights
  split
  · exact fiber.last.nonnegative axis
  · exact fiber.first.nonnegative axis

/-- Move the sign factor to the original normalized coefficient value. -/
private theorem row_signed_product (sign value coefficient weight : Rational) :
    sign * (coefficient * value * weight) = (sign * value) * (coefficient * weight) := by
  ring1

/-- A common weak sign of the original ratios in the group gives the same sign of its fiber coefficient. -/
private theorem grouped_signed {labels : Fin 4 → Bool} (fiber : TetraFiber labels) (order : Nat)
    (sign : Rational) (rows : List (Term Rational 4 × Rational)) (positive : Positive (rows.map Prod.fst))
    (signed : ∀ row, row ∈ rows → degreeOn row.1.monomial labels = order → 0 ≤ sign * row.2) :
    0 ≤ sign * grouped fiber order rows := by
  induction rows with
  | nil =>
    change 0 ≤ sign * 0
    rw [mul_zero]
  | cons row tail ih =>
    have admitted : 0 < row.1.coefficient ∧ Positive (tail.map Prod.fst) := positive
    have remaining := ih admitted.2 (fun term member => signed term (.tail _ member))
    change 0 ≤ sign *
      ((if degreeOn row.1.monomial labels = order then rowValue fiber row else 0) + grouped fiber order tail)
    by_cases inGroup : degreeOn row.1.monomial labels = order
    · rw [ite_eq_left inGroup, mul_add]
      have scalar : 0 ≤ sign * rowValue fiber row := by
        let weights := endpointWeights fiber
        have nonnegative := basisWeight_nonnegative row.1 admitted.1 weights (endpointWeights_nonnegative fiber)
        change 0 ≤ sign * (row.1.coefficient * row.2 * row.1.monomial.eval weights)
        rw [row_signed_product]
        exact mul_nonneg_direct (signed row (.head _) inGroup) nonnegative
      have total := add_le_add_direct scalar remaining
      rw [zero_add] at total
      exact total
    · rw [ite_eq_right inGroup, zero_add]
      exact remaining

/-- An original row has the expected total degree and signs on the selected sides of the pivot. -/
public def RowSigned (labels : Fin 4 → Bool) (degree pivot : Nat)
    (row : Term Rational 4 × Rational) : Prop :=
  row.1.monomial.totalDegree = degree ∧
    (degreeOn row.1.monomial labels < pivot → row.2 ≤ 0) ∧
    (pivot < degreeOn row.1.monomial labels → 0 ≤ row.2)

/-- Each row condition is decidable by its original degree and normalized coefficient. -/
private instance (labels : Fin 4 → Bool) (degree pivot : Nat) (row : Term Rational 4 × Rational) :
    Decidable (RowSigned labels degree pivot row) := by
  unfold RowSigned
  infer_instance

/-- The largest true-face degree with a negative original coefficient, or zero when none occur. -/
public def lastNegative (labels : Fin 4 → Bool) : List (Term Rational 4 × Rational) → Nat
  | [] => 0
  | row :: tail =>
    let remaining := lastNegative labels tail
    if row.2 < 0 then max (degreeOn row.1.monomial labels) remaining else remaining

set_option genInjectivity false in
/-- The exact first rejected row or an accepted uniform coefficient-sign transition. -/
public inductive GroupInspection (tables : Tables equation box index)
    (saved : Checked tables.polynomial tables.basis) (labels : Fin 4 → Bool) where
  /-- The last negative row requests a pivot beyond the displayed total degree. -/
  | degreeExceeded (pivot : Nat) (computed : pivot = lastNegative labels saved.candidate.rows)
      (exceeded : equation.totalDegree < pivot)
  /-- An original row fails the degree or sign condition at the selected pivot. -/
  | invalid (pivot : Fin (equation.totalDegree + 1))
      (computed : pivot.val = lastNegative labels saved.candidate.rows)
      (row : Fin saved.candidate.rows.length)
      (failed : ¬ RowSigned labels equation.totalDegree pivot.val (saved.candidate.rows.get row))
  /-- Every original row supports the same finite pivot. -/
  | accepted (pivot : Fin (equation.totalDegree + 1))
      (computed : pivot.val = lastNegative labels saved.candidate.rows)
      (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val (saved.candidate.rows.get row))

/-- Locate a transition using the last negative degree and verify the actual original rows once. -/
public def inspectGroups (tables : Tables equation box index)
    (saved : Checked tables.polynomial tables.basis) (labels : Fin 4 → Bool) :
    GroupInspection tables saved labels :=
  let degree := equation.totalDegree
  let candidate := lastNegative labels saved.candidate.rows
  if fits : candidate < degree + 1 then
    let pivot : Fin (degree + 1) := ⟨candidate, fits⟩
    match Purelib.Data.Fin.Check.check (fun row : Fin saved.candidate.rows.length =>
        RowSigned labels degree pivot.val (saved.candidate.rows.get row)) with
    | .invalid row failed => .invalid pivot rfl row failed
    | .valid checked => .accepted pivot rfl checked
  else .degreeExceeded candidate rfl (Nat.lt_of_succ_le (Nat.le_of_not_gt fits))

namespace RowSigned

variable {tables : Tables equation box index} {saved : Checked tables.polynomial tables.basis}
  {labels : Fin 4 → Bool} {pivot : Fin (equation.totalDegree + 1)}

/-- Checking all original indices establishes the row condition at any actual list occurrence. -/
private theorem of_mem (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) {row : Term Rational 4 × Rational} (member : row ∈ saved.candidate.rows) :
    RowSigned labels equation.totalDegree pivot.val row := by
  obtain ⟨position, same⟩ := List.mem_iff_get.mp member
  exact same ▸ checked position

/-- Every checked grouped row has the exact original total degree used for fiber evaluation. -/
public theorem homogeneous (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) :
    ∀ row, row ∈ saved.candidate.rows → row.1.monomial.totalDegree = equation.totalDegree :=
  fun _ member => (of_mem checked member).1

/-- All actual fiber coefficients strictly before the checked pivot are nonpositive. -/
public theorem before (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels) (order : Fin (equation.totalDegree + 1))
    (beforePivot : order.val < pivot.val) : fiberCoefficients tables saved fiber order ≤ 0 := by
  have positive : Positive (saved.candidate.rows.map Prod.fst) := saved.candidate.basisTerms.symm ▸ saved.positive
  have signed (row : Term Rational 4 × Rational) (member : row ∈ saved.candidate.rows)
      (inGroup : degreeOn row.1.monomial labels = order.val) : 0 ≤ -1 * row.2 := by
    have negative := (of_mem checked member).2.1 (inGroup.symm ▸ beforePivot)
    have adjusted := neg_le_neg_direct negative
    rw [neg_zero] at adjusted
    rw [neg_mul, one_mul]
    exact adjusted
  have groupedNegative := grouped_signed fiber order.val (-1) saved.candidate.rows positive signed
  rw [neg_mul, one_mul] at groupedNegative
  have reverse := neg_le_neg_direct groupedNegative
  rw [neg_zero, neg_neg] at reverse
  exact reverse

/-- All actual fiber coefficients strictly after the checked pivot are nonnegative. -/
public theorem after (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels) (order : Fin (equation.totalDegree + 1))
    (afterPivot : pivot.val < order.val) : 0 ≤ fiberCoefficients tables saved fiber order := by
  have positive : Positive (saved.candidate.rows.map Prod.fst) := saved.candidate.basisTerms.symm ▸ saved.positive
  have signed (row : Term Rational 4 × Rational) (member : row ∈ saved.candidate.rows)
      (inGroup : degreeOn row.1.monomial labels = order.val) : 0 ≤ 1 * row.2 := by
    rw [one_mul]
    exact (of_mem checked member).2.2 (inGroup.symm ▸ afterPivot)
  have groupedPositive := grouped_signed fiber order.val 1 saved.candidate.rows positive signed
  rw [one_mul] at groupedPositive
  exact groupedPositive

end RowSigned

end Purelib.Geometry.Surfaces.Implicit.FaceValueRange.Simplex
