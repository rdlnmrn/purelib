module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact affine triangle cuts through an original vertex -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut.Vertex

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Topology.Surface.Triangulation.Corner
  (cyclic_positions nextPosition previousPosition next_position_ne previous_position_ne)

variable {levels : Fin 3 → Rational} {vertex : Fin 3}

set_option genInjectivity false in
/-- A cut on the original edge complementary to the only off-plane vertex. -/
public structure Edge (levels : Fin 3 → Rational) where
  /-- The only original vertex that does not lie in the cutting plane. -/
  offPlane : Fin 3
  /-- The actual remaining vertex has nonzero level. -/
  nonzero : levels offPlane ≠ 0
  /-- All other original vertices have exactly zero level. -/
  otherZero : ∀ slot, slot ≠ offPlane → levels slot = 0

set_option genInjectivity false in
/-- A cut from an original on-plane vertex to the inside of its original opposite edge. -/
public structure Chord (levels : Fin 3 → Rational) (vertex : Fin 3) where
  /-- The displayed original vertex is in the cut. -/
  zero : levels vertex = 0
  /-- The sign choice making the outgoing opposite-edge level negative. -/
  reverse : Bool
  /-- The next original vertex is strictly on one side of the cut. -/
  first : oriented reverse (levels (nextPosition vertex)) < 0
  /-- The previous original vertex is strictly on the other side of the cut. -/
  last : 0 < oriented reverse (levels (previousPosition vertex))

set_option genInjectivity false in
/-- The complete cut shapes when the specified original vertex lies on the plane. -/
public inductive Outcome (levels : Fin 3 → Rational) (vertex : Fin 3) where
  /-- The whole original triangle has zero level. -/
  | all (zero : ∀ slot, levels slot = 0)
  /-- The zero set is an original triangle edge. -/
  | edge (saved : Edge levels)
  /-- The original on-plane vertex is the only zero point. -/
  | point (zero : levels vertex = 0) (reverse : Bool)
      (first : 0 < oriented reverse (levels (nextPosition vertex)))
      (last : 0 < oriented reverse (levels (previousPosition vertex)))
  /-- The zero set joins that original vertex to an interior point of its opposite edge. -/
  | chord (saved : Chord levels vertex)

/-- The sign of a nonzero rational is decided by its exact order. -/
private theorem signed (value : Rational) (nonzero : value ≠ 0) : value < 0 ∨ 0 < value :=
  match Basic.le_total value 0 with
  | .inl negative => .inl (lt_of_le_of_ne negative nonzero)
  | .inr positive => .inr (lt_of_le_of_ne positive nonzero.symm)

/-- An original negative value becomes a positive value after sign reversal. -/
private theorem reversePositive {value : Rational} (negative : value < 0) : 0 < -value := by
  have reversed := Arithmetic.neg_lt_neg_direct negative
  rwa [show -(0 : Rational) = 0 by ring1] at reversed

/-- An original positive value becomes a negative value after sign reversal. -/
private theorem reverseNegative {value : Rational} (positive : 0 < value) : -value < 0 := by
  have reversed := Arithmetic.neg_lt_neg_direct positive
  rwa [show -(0 : Rational) = 0 by ring1] at reversed

/-- Check the other two original readings after an exact zero vertex has been found. -/
public def check (levels : Fin 3 → Rational) (vertex : Fin 3) (zero : levels vertex = 0) : Outcome levels vertex := by
  let next := nextPosition vertex
  let previous := previousPosition vertex
  if firstZero : levels next = 0 then
    if lastZero : levels previous = 0 then
      exact .all (fun slot => by
        rcases cyclic_positions vertex slot with rfl | rfl | rfl
        · exact zero
        · exact firstZero
        · exact lastZero)
    else
      exact .edge ⟨previous, lastZero, fun slot different => by
        rcases cyclic_positions vertex slot with rfl | rfl | rfl
        · exact zero
        · exact firstZero
        · exact (different rfl).elim⟩
  else if lastZero : levels previous = 0 then
    exact .edge ⟨next, firstZero, fun slot different => by
      rcases cyclic_positions vertex slot with rfl | rfl | rfl
      · exact zero
      · exact (different rfl).elim
      · exact lastZero⟩
  else if firstNegative : levels next < 0 then
    if lastNegative : levels previous < 0 then
      exact .point zero true (reversePositive firstNegative) (reversePositive lastNegative)
    else
      exact .chord ⟨zero, false, firstNegative, (signed _ lastZero).resolve_left lastNegative⟩
  else if lastNegative : levels previous < 0 then
    exact .chord ⟨zero, true, reverseNegative ((signed _ firstZero).resolve_left firstNegative),
      reversePositive lastNegative⟩
  else
    exact .point zero false ((signed _ firstZero).resolve_left firstNegative)
      ((signed _ lastZero).resolve_left lastNegative)

/-- With the chosen vertex at level zero, both other original weighted levels determine the cut. -/
private theorem balance_iff (zero : levels vertex = 0) (reverse : Bool) (weights : Fin 3 → Rational) :
    sumFin (fun slot => weights slot * levels slot) = 0 ↔
      weights (nextPosition vertex) * oriented reverse (levels (nextPosition vertex)) +
        weights (previousPosition vertex) * oriented reverse (levels (previousPosition vertex)) = 0 := by
  rw [sum_cyclic _ vertex, zero, mul_zero, zero_add]
  cases reverse
  · exact ⟨id, id⟩
  · change _ = 0 ↔ weights (nextPosition vertex) * -levels (nextPosition vertex) +
      weights (previousPosition vertex) * -levels (previousPosition vertex) = 0
    have reflected : weights (nextPosition vertex) * -levels (nextPosition vertex) +
        weights (previousPosition vertex) * -levels (previousPosition vertex) =
          -(weights (nextPosition vertex) * levels (nextPosition vertex) +
            weights (previousPosition vertex) * levels (previousPosition vertex)) := by ring1
    rw [reflected]
    exact ⟨fun cut => by rw [cut]; ring1, fun cut => by
      have restored := congrArg Neg.neg cut
      rwa [neg_neg, show -(0 : Rational) = 0 by ring1] at restored⟩

/-- An original wholly on-plane face has zero level at all its affine combinations. -/
public theorem all_zero (zero : ∀ slot, levels slot = 0) (weights : Fin 3 → Rational) :
    sumFin (fun slot => weights slot * levels slot) = 0 := by
  rw [sum_cyclic _ 0, zero 0, zero (nextPosition 0), zero (previousPosition 0)]
  ring1

/-- The on-plane original edge consists exactly of combinations with zero weight on its opposite vertex. -/
public theorem Edge.zero_iff (saved : Edge levels) (weights : Fin 3 → Rational) :
    sumFin (fun slot => weights slot * levels slot) = 0 ↔ weights saved.offPlane = 0 := by
  rw [sum_cyclic _ saved.offPlane,
    saved.otherZero _ (next_position_ne saved.offPlane), saved.otherZero _ (previous_position_ne saved.offPlane).1,
    mul_zero, mul_zero, add_zero, add_zero]
  constructor
  · intro zero
    calc
      _ = weights saved.offPlane * (levels saved.offPlane * (levels saved.offPlane)⁻¹) := by
        rw [Fraction.Field.mul_inv_cancel _ saved.nonzero, mul_one]
      _ = (weights saved.offPlane * levels saved.offPlane) * (levels saved.offPlane)⁻¹ := by ring1
      _ = 0 := by rw [zero, zero_mul]
  · intro weightZero
    rw [weightZero, zero_mul]

/-- Two strictly same-side vertices force the whole zero set onto the one original on-plane vertex. -/
public theorem point_zero_iff (zero : levels vertex = 0) (reverse : Bool)
    (first : 0 < oriented reverse (levels (nextPosition vertex)))
    (last : 0 < oriented reverse (levels (previousPosition vertex)))
    (weights : Fin 3 → Rational) (convex : ∀ slot, 0 ≤ weights slot) :
    sumFin (fun slot => weights slot * levels slot) = 0 ↔
      weights (nextPosition vertex) = 0 ∧ weights (previousPosition vertex) = 0 := by
  refine (balance_iff zero reverse weights).trans ⟨?_, ?_⟩
  · intro balanced
    have weightsZero {p q a b : Rational} (wp : 0 ≤ p) (wq : 0 ≤ q) (ap : 0 < a) (bp : 0 < b)
        (total : p * a + q * b = 0) : p = 0 := by
      if nz : p = 0 then exact nz
      else
        have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct
          (Arithmetic.mul_pos_direct (lt_of_le_of_ne wp (Ne.symm nz)) ap) (Arithmetic.mul_nonneg_direct wq bp.le)
        rw [total] at positive
        exact ((lt_irrefl (0 : Rational)) positive).elim
    exact ⟨weightsZero (convex _) (convex _) first last balanced,
      weightsZero (convex _) (convex _) last first ((add_comm _ _).trans balanced)⟩
  · rintro ⟨next, previous⟩
    rw [next, previous, zero_mul, zero_mul, add_zero]

namespace Chord

/-- The signed difference along the original opposite edge is strictly positive. -/
private theorem rise_pos (saved : Chord levels vertex) :
    0 < oriented saved.reverse (levels (previousPosition vertex)) -
      oriented saved.reverse (levels (nextPosition vertex)) := Arithmetic.sub_pos_direct (saved.first.trans saved.last)

/-- The cut clock runs from the original next vertex to the original previous vertex. -/
public def clock (saved : Chord levels vertex) : Rational :=
  let first := oriented saved.reverse (levels (nextPosition vertex))
  let last := oriented saved.reverse (levels (previousPosition vertex))
  (-first) / (last - first)

/-- The opposite-edge crossing is strictly between its original endpoints. -/
public theorem clock_inside (saved : Chord levels vertex) : 0 < saved.clock ∧ saved.clock < 1 := by
  refine ⟨Field.div_pos_direct (reversePositive saved.first) saved.rise_pos, ?_⟩
  apply (Field.div_lt_iff_pos saved.rise_pos).mpr
  rw [one_mul, show -oriented saved.reverse (levels (nextPosition vertex)) =
    0 - oriented saved.reverse (levels (nextPosition vertex)) by ring1]
  exact Arithmetic.sub_lt_sub_right_direct saved.last _

/-- Multiplying the exact crossing clock by its actual edge rise returns the start depth. -/
private theorem clock_mul_rise (saved : Chord levels vertex) :
    saved.clock * (oriented saved.reverse (levels (previousPosition vertex)) -
      oriented saved.reverse (levels (nextPosition vertex))) = -oriented saved.reverse (levels (nextPosition vertex)) :=
  Fraction.Field.div_mul_cancel_of_ne _ _ saved.rise_pos.ne'

/-- The chord runs from the original zero vertex at zero to the new opposite-edge point at one. -/
public def weights (saved : Chord levels vertex) (time : Rational) (slot : Fin 3) : Rational :=
  if slot = vertex then 1 - time
  else if slot = nextPosition vertex then time * (1 - saved.clock)
  else time * saved.clock

/-- The three chord weights retain their original vertex order. -/
public theorem weights_read (saved : Chord levels vertex) (time : Rational) :
    saved.weights time vertex = 1 - time ∧ saved.weights time (nextPosition vertex) = time * (1 - saved.clock) ∧
      saved.weights time (previousPosition vertex) = time * saved.clock := by
  unfold weights
  rw [ite_eq_left rfl, ite_eq_right (next_position_ne vertex), ite_eq_left rfl,
    ite_eq_right (previous_position_ne vertex).1, ite_eq_right (previous_position_ne vertex).2]
  exact ⟨rfl, rfl, rfl⟩

/-- Every unit chord clock gives a convex combination in the original triangle. -/
public theorem weights_convex (saved : Chord levels vertex) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    (∀ slot, 0 ≤ saved.weights time slot) ∧ sumFin (saved.weights time) = 1 := by
  have read := saved.weights_read time
  constructor
  · intro slot
    rcases cyclic_positions vertex slot with rfl | rfl | rfl
    · rw [read.1]; exact Arithmetic.sub_nonneg_direct unit.2
    · rw [read.2.1]
      exact Arithmetic.mul_nonneg_direct unit.1 (Arithmetic.sub_nonneg_direct saved.clock_inside.2.le)
    · rw [read.2.2]; exact Arithmetic.mul_nonneg_direct unit.1 saved.clock_inside.1.le
  · rw [sum_cyclic _ vertex, read.1, read.2.1, read.2.2]
    ring1

/-- Every chord clock obeys the original affine zero equation. -/
public theorem weights_zero (saved : Chord levels vertex) (time : Rational) :
    sumFin (fun slot => saved.weights time slot * levels slot) = 0 := by
  let first := oriented saved.reverse (levels (nextPosition vertex))
  let last := oriented saved.reverse (levels (previousPosition vertex))
  apply (balance_iff saved.zero saved.reverse (saved.weights time)).mpr
  change saved.weights time (nextPosition vertex) * first + saved.weights time (previousPosition vertex) * last = 0
  rw [(saved.weights_read time).2.1, (saved.weights_read time).2.2]
  calc
    _ = time * (first + saved.clock * (last - first)) := by ring1
    _ = 0 := by rw [show saved.clock * (last - first) = -first from saved.clock_mul_rise]; ring1

/-- Recover the unique ordered chord parameter using the original two off-vertex weights. -/
public def locate (saved : Chord levels vertex) (point : Fin 3 → Rational)
    (convex : ∀ slot, 0 ≤ point slot) (total : sumFin point = 1)
    (zero : sumFin (fun slot => point slot * levels slot) = 0) :
    {time : Rational // (0 ≤ time ∧ time ≤ 1) ∧ ∀ slot, saved.weights time slot = point slot} := by
  let next := nextPosition vertex
  let previous := previousPosition vertex
  let time := point next + point previous
  let first := oriented saved.reverse (levels next)
  let last := oriented saved.reverse (levels previous)
  let rise := last - first
  have sum : point vertex + time = 1 := by
    calc
      _ = point vertex + point next + point previous := by ring1
      _ = _ := (sum_cyclic point vertex).symm.trans total
  have upper : time ≤ 1 := (zero_add time).symm.trans_le
    ((Arithmetic.add_le_add_direct (convex vertex) (Basic.le_refl time)).trans_eq sum)
  have read := saved.weights_read time
  have balance : point next * first + point previous * last = 0 :=
    (balance_iff saved.zero saved.reverse point).mp zero
  have scaled : (time * saved.clock) * rise = point previous * rise := by
    calc
      _ = time * (saved.clock * rise) := by ring1
      _ = time * -first := by rw [show saved.clock * rise = -first from saved.clock_mul_rise]
      _ = point previous * rise - (point next * first + point previous * last) := by ring1
      _ = _ := by rw [balance]; ring1
  have prev : time * saved.clock = point previous :=
    Fraction.Field.mul_right_cancel_of_ne (show rise ≠ 0 from saved.rise_pos.ne') scaled
  have nonneg : 0 ≤ time := (zero_add 0).symm.trans_le
    (Arithmetic.add_le_add_direct (convex next) (convex previous))
  refine ⟨time, ⟨nonneg, upper⟩, fun slot => ?_⟩
  rcases cyclic_positions vertex slot with rfl | rfl | rfl
  · calc
      _ = 1 - time := read.1
      _ = (point slot + time) - time := by rw [sum]
      _ = _ := by ring1
  · calc
      _ = time * (1 - saved.clock) := read.2.1
      _ = time - time * saved.clock := by ring1
      _ = time - point previous := by rw [prev]
      _ = _ := by ring1
  · exact read.2.2.trans prev

end Chord
end Purelib.Geometry.Surfaces.Triangulation.AffineCut.Vertex
