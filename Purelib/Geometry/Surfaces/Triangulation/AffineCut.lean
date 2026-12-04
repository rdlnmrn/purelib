module

public import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Data.Rat.Fraction
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Cases
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The exact transverse affine cut of an oriented triangle -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Topology.Surface.Triangulation.Corner
  (cyclic_positions nextPosition previousPosition next_position_ne previous_position_ne)

/-- Optionally reverse the common sign of the affine vertex readings. -/
@[expose] public def oriented (reverse : Bool) (reading : Rational) : Rational :=
  if reverse then -reading else reading

/-- The apex and both opposite vertices have strictly opposite affine signs. -/
@[expose] public def Fits (levels : Fin 3 → Rational) (apex : Fin 3) (reverse : Bool) : Prop :=
  oriented reverse (levels apex) < 0 ∧
    0 < oriented reverse (levels (nextPosition apex)) ∧
    0 < oriented reverse (levels (previousPosition apex))

/-- The strict sign test uses just the exact rational vertex readings. -/
public instance (levels : Fin 3 → Rational) (apex : Fin 3) (reverse : Bool) :
    Decidable (Fits levels apex reverse) := by
  unfold Fits
  infer_instance

set_option genInjectivity false in
/-- The selected original apex of a transverse affine cut. -/
public structure Crossing (levels : Fin 3 → Rational) where
  /-- The actual opposite-sign vertex of the original oriented face. -/
  apex : Fin 3
  /-- The sign shift making that vertex negative. -/
  reverse : Bool
  /-- The exact three retained signed vertex tests. -/
  fits : Fits levels apex reverse

set_option genInjectivity false in
/-- A finite affine cut check keeps the actual transversality evidence or the original obstruction. -/
public inductive Outcome (levels : Fin 3 → Rational) where
  /-- The zero line passes through an exact original corner. -/
  | vertex (index : Fin 3) (zero : levels index = 0)
  /-- No original corner satisfies either of the two strict transverse sign patterns. -/
  | noTransverse (nonzero : ∀ index, levels index ≠ 0) (missing : ∀ index reverse, ¬ Fits levels index reverse)
  /-- An original corner and both strict opposite signs specify the full crossing. -/
  | transverse (saved : Crossing levels)

/-- Find the original apex by checking the finite original signed vertex bank. -/
public def check (levels : Fin 3 → Rational) : Outcome levels := by
  match Check.check (fun index => levels index ≠ 0) with
  | .invalid index failure =>
    if zero : levels index = 0 then
      exact .vertex index zero
    else
      exact (failure zero).elim
  | .valid nonzero =>
    match Check.check (fun index => ¬ Fits levels index false ∧ ¬ Fits levels index true) with
    | .valid missing =>
      exact .noTransverse nonzero (fun index reverse => Bool.casesOn reverse (missing index).1 (missing index).2)
    | .invalid index failure =>
      if first : Fits levels index false then
        exact .transverse ⟨index, false, first⟩
      else if last : Fits levels index true then
        exact .transverse ⟨index, true, last⟩
      else
        exact (failure ⟨first, last⟩).elim

/-- Read a finite triangle sum starting at any cyclic corner. -/
public theorem sum_cyclic (values : Fin 3 → Rational) (apex : Fin 3) :
    sumFin values = values apex + values (nextPosition apex) + values (previousPosition apex) := by
  have total : sumFin values = values 0 + (values 1 + (values 2 + 0)) := by
    rw [sumFin_succ, sumFin_succ, sumFin_succ]
    rfl
  rw [total]
  rcases three apex with rfl | rfl | rfl
  · change _ = values 0 + values 1 + values 2
    ring1
  · change _ = values 1 + values 2 + values 0
    ring1
  · change _ = values 2 + values 0 + values 1
    ring1

/-- Assign the given three values in the actual face's cyclic order. -/
private def cyclic (apex : Fin 3) (first next previous : Rational) (index : Fin 3) : Rational :=
  if index = apex then first else if index = nextPosition apex then next else previous

/-- The three cyclic assignments read the exact supplied values. -/
private theorem cyclic_readings (apex : Fin 3) (first next previous : Rational) :
    cyclic apex first next previous apex = first ∧
      cyclic apex first next previous (nextPosition apex) = next ∧
      cyclic apex first next previous (previousPosition apex) = previous := by
  unfold cyclic
  rw [ite_eq_left rfl, ite_eq_right (next_position_ne apex), ite_eq_left rfl,
    ite_eq_right (previous_position_ne apex).1, ite_eq_right (previous_position_ne apex).2]
  exact ⟨rfl, rfl, rfl⟩

namespace Crossing

variable {levels : Fin 3 → Rational}

/-- The original signed reading at the selected apex. -/
private abbrev tip (saved : Crossing levels) : Rational := oriented saved.reverse (levels saved.apex)

/-- The positive change of signed level along the outward edge to the next vertex. -/
private abbrev entryRise (saved : Crossing levels) : Rational :=
  oriented saved.reverse (levels (nextPosition saved.apex)) - saved.tip

/-- The positive change of signed level from the apex to its previous vertex. -/
private abbrev exitRise (saved : Crossing levels) : Rational :=
  oriented saved.reverse (levels (previousPosition saved.apex)) - saved.tip

/-- The apex depth below zero is positive. -/
private theorem tipDepth_pos (saved : Crossing levels) : 0 < -saved.tip := by
  have positive := Arithmetic.neg_lt_neg_direct saved.fits.1
  rwa [show -(0 : Rational) = 0 by ring1] at positive

/-- The outward entry rise is positive. -/
private theorem entryRise_pos (saved : Crossing levels) : 0 < saved.entryRise :=
  Arithmetic.sub_pos_direct (saved.fits.1.trans saved.fits.2.1)

/-- The outward exit rise is positive. -/
private theorem exitRise_pos (saved : Crossing levels) : 0 < saved.exitRise :=
  Arithmetic.sub_pos_direct (saved.fits.1.trans saved.fits.2.2)

/-- The exact edge clock from the apex to the next original corner. -/
public def entryClock (saved : Crossing levels) : Rational := -saved.tip / saved.entryRise

/-- The exact edge clock from the apex to the previous original corner. -/
public def exitClock (saved : Crossing levels) : Rational := -saved.tip / saved.exitRise

/-- The original entering edge is cut strictly inside its unit clock. -/
public theorem entryClock_inside (saved : Crossing levels) : 0 < saved.entryClock ∧ saved.entryClock < 1 := by
  refine ⟨Field.div_pos_direct saved.tipDepth_pos saved.entryRise_pos, ?_⟩
  apply (Field.div_lt_iff_pos saved.entryRise_pos).mpr
  rw [one_mul]
  have bound := Arithmetic.sub_lt_sub_right_direct saved.fits.2.1 saved.tip
  exact (show -saved.tip = 0 - saved.tip by ring1).trans_lt bound

/-- The original exiting edge is cut strictly inside its unit clock. -/
public theorem exitClock_inside (saved : Crossing levels) : 0 < saved.exitClock ∧ saved.exitClock < 1 := by
  refine ⟨Field.div_pos_direct saved.tipDepth_pos saved.exitRise_pos, ?_⟩
  apply (Field.div_lt_iff_pos saved.exitRise_pos).mpr
  rw [one_mul]
  have bound := Arithmetic.sub_lt_sub_right_direct saved.fits.2.2 saved.tip
  exact (show -saved.tip = 0 - saved.tip by ring1).trans_lt bound

/-- The full oriented segment from the entering edge point to the exiting edge point in original weights. -/
public def weights (saved : Crossing levels) (time : Rational) : Fin 3 → Rational :=
  cyclic saved.apex ((1 - time) * (1 - saved.entryClock) + time * (1 - saved.exitClock))
    ((1 - time) * saved.entryClock) (time * saved.exitClock)

/-- Every normalized cut position has these actual three original weights. -/
public theorem weights_readings (saved : Crossing levels) (time : Rational) :
    saved.weights time saved.apex = (1 - time) * (1 - saved.entryClock) + time * (1 - saved.exitClock) ∧
      saved.weights time (nextPosition saved.apex) = (1 - time) * saved.entryClock ∧
      saved.weights time (previousPosition saved.apex) = time * saved.exitClock :=
  cyclic_readings _ _ _ _

/-- Each original barycentric coordinate is affine between the two cut endpoints. -/
public theorem weights_affine (saved : Crossing levels) (time : Rational) (slot : Fin 3) :
    saved.weights time slot = (1 - time) * saved.weights 0 slot + time * saved.weights 1 slot := by
  have current := saved.weights_readings time
  have first := saved.weights_readings 0
  have last := saved.weights_readings 1
  rcases cyclic_positions saved.apex slot with rfl | rfl | rfl
  · rw [current.1, first.1, last.1]
    ring1
  · rw [current.2.1, first.2.1, last.2.1]
    ring1
  · rw [current.2.2, first.2.2, last.2.2]
    ring1

/-- Every actual point of the closed cut segment belongs to the original triangle. -/
public theorem weights_convex (saved : Crossing levels) (time : Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) :
    (∀ index, 0 ≤ saved.weights time index) ∧ sumFin (saved.weights time) = 1 := by
  have read := saved.weights_readings time
  have first := saved.entryClock_inside
  have last := saved.exitClock_inside
  have remaining := Arithmetic.sub_nonneg_direct unit.2
  refine ⟨fun index => ?_, ?_⟩
  · rcases cyclic_positions saved.apex index with rfl | rfl | rfl
    · rw [read.1]
      exact (show (0 : Rational) = 0 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct remaining (Arithmetic.sub_nonneg_direct first.2.le))
          (Arithmetic.mul_nonneg_direct unit.1 (Arithmetic.sub_nonneg_direct last.2.le)))
    · rw [read.2.1]
      exact Arithmetic.mul_nonneg_direct remaining first.1.le
    · rw [read.2.2]
      exact Arithmetic.mul_nonneg_direct unit.1 last.1.le
  · rw [sum_cyclic _ saved.apex, read.1, read.2.1, read.2.2]
    ring1

/-- The two exact outward edge clocks cancel their affine signed levels. -/
private theorem clocks_zero (saved : Crossing levels) :
    saved.entryClock * saved.entryRise = -saved.tip ∧ saved.exitClock * saved.exitRise = -saved.tip :=
  ⟨Fraction.Field.div_mul_cancel_of_ne _ _ saved.entryRise_pos.ne',
    Fraction.Field.div_mul_cancel_of_ne _ _ saved.exitRise_pos.ne'⟩

/-- The affine value commutes with the same common sign reversal. -/
private theorem affine_oriented (reverse : Bool) (levels point : Fin 3 → Rational) (apex : Fin 3) :
    sumFin (fun index => point index * oriented reverse (levels index)) =
      oriented reverse (sumFin (fun index => point index * levels index)) := by
  cases reverse
  · rfl
  · rw [sum_cyclic _ apex, sum_cyclic (fun index => point index * levels index) apex]
    change point apex * (-levels apex) + point (nextPosition apex) * (-levels (nextPosition apex)) +
      point (previousPosition apex) * (-levels (previousPosition apex)) =
      -(point apex * levels apex + point (nextPosition apex) * levels (nextPosition apex) +
        point (previousPosition apex) * levels (previousPosition apex))
    ring1

/-- Either sign of an exact zero still reads zero. -/
private theorem oriented_zero (reverse : Bool) : oriented reverse 0 = 0 := by
  cases reverse <;> decide +kernel

/-- A vanishing signed reading identifies an original zero. -/
private theorem zero_of_oriented (reverse : Bool) (reading : Rational) (zero : oriented reverse reading = 0) :
    reading = 0 := by
  cases reverse
  · exact zero
  · change -reading = 0 at zero
    have reflected := congrArg Neg.neg zero
    rw [neg_neg, show -(0 : Rational) = 0 by ring1] at reflected
    exact reflected

/-- Every displayed segment position is an exact zero of the original signed affine equation. -/
public theorem weights_level_zero (saved : Crossing levels) (time : Rational) :
    sumFin (fun index => saved.weights time index * levels index) = 0 := by
  let point := saved.weights time
  have read := saved.weights_readings time
  have clocks := saved.clocks_zero
  have signed : sumFin (fun index => point index * oriented saved.reverse (levels index)) = 0 := by
    rw [sum_cyclic _ saved.apex]
    change saved.weights time saved.apex * saved.tip + saved.weights time (nextPosition saved.apex) *
      oriented saved.reverse (levels (nextPosition saved.apex)) +
      saved.weights time (previousPosition saved.apex) * oriented saved.reverse
        (levels (previousPosition saved.apex)) = 0
    rw [read.1, read.2.1, read.2.2]
    calc
      _ = saved.tip + (1 - time) * (saved.entryClock * saved.entryRise) +
          time * (saved.exitClock * saved.exitRise) := by ring1
      _ = _ := by rw [clocks.1, clocks.2]; ring1
  rw [affine_oriented saved.reverse levels point saved.apex] at signed
  exact zero_of_oriented saved.reverse _ signed

/-- Every convex affine zero gives its exact parameter on the same ordered cut segment.

The two positive edge rises convert the original opposite weights to
complementary cut parameters. The third weight follows from the same
original normalization.
-/
public def locate (saved : Crossing levels) (point : Fin 3 → Rational)
    (convex : ∀ index, 0 ≤ point index) (total : sumFin point = 1)
    (zero : sumFin (fun index => point index * levels index) = 0) :
    {time : Rational // (0 ≤ time ∧ time ≤ 1) ∧ ∀ index, saved.weights time index = point index} := by
  let a := saved.apex
  let b := nextPosition a
  let c := previousPosition a
  let depth := -saved.tip
  let entry := point b * saved.entryRise / depth
  let exit := point c * saved.exitRise / depth
  have depthPositive : 0 < depth := saved.tipDepth_pos
  have entryNonneg : 0 ≤ entry :=
    Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (convex b) saved.entryRise_pos.le) depthPositive.le
  have exitNonneg : 0 ≤ exit :=
    Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (convex c) saved.exitRise_pos.le) depthPositive.le
  have sum : point a + point b + point c = 1 := (sum_cyclic point a).symm.trans total
  have level : sumFin (fun index => point index * oriented saved.reverse (levels index)) = 0 := by
    rw [affine_oriented saved.reverse levels point a, zero]
    exact oriented_zero saved.reverse
  rw [sum_cyclic _ a] at level
  have rises : point b * saved.entryRise + point c * saved.exitRise = depth := by
    calc
      _ = (point a * saved.tip + point b * oriented saved.reverse (levels b) +
            point c * oriented saved.reverse (levels c)) - (point a + point b + point c) * saved.tip := by ring1
      _ = _ := by
        change _ = -saved.tip
        change point a * saved.tip + point b * oriented saved.reverse (levels b) +
          point c * oriented saved.reverse (levels c) = 0 at level
        rw [level, sum]
        ring1
  have parameters : entry + exit = 1 := by
    unfold entry exit
    calc
      _ = (point b * saved.entryRise + point c * saved.exitRise) / depth := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = 1 := by
        rw [rises, Fraction.Field.div_eq_mul_inv_direct, mul_comm depth,
          Fraction.Field.inv_mul_cancel depth depthPositive.ne']
  have exitUpper : exit ≤ 1 := (zero_add exit).symm.trans_le
    ((Arithmetic.add_le_add_direct entryNonneg (Basic.le_refl _)).trans_eq parameters)
  let unit : 0 ≤ exit ∧ exit ≤ 1 := ⟨exitNonneg, exitUpper⟩
  have remaining : 1 - exit = entry := by rw [← parameters]; ring1
  have scaleBack (weight rise : Rational) (risePositive : 0 < rise) :
      (weight * rise / depth) * (depth / rise) = weight := by
    calc
      _ = ((weight * rise / depth) * depth) / rise := by
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ depthPositive.ne']
        rw [Fraction.Field.div_eq_mul_inv_direct]
        calc
          _ = weight * (rise⁻¹ * rise) := by ring1
          _ = _ := by rw [Fraction.Field.inv_mul_cancel rise risePositive.ne', mul_one]
  have shown := saved.weights_readings exit
  have first : saved.weights exit b = point b := by
    rw [shown.2.1, remaining]
    exact scaleBack (point b) saved.entryRise saved.entryRise_pos
  have last : saved.weights exit c = point c :=
    shown.2.2.trans (scaleBack (point c) saved.exitRise saved.exitRise_pos)
  have entire := (sum_cyclic (saved.weights exit) a).symm.trans (saved.weights_convex exit unit).2
  change saved.weights exit a + saved.weights exit b + saved.weights exit c = 1 at entire
  rw [first, last] at entire
  have tip : saved.weights exit a = point a := by
    calc
      _ = (saved.weights exit a + point b + point c) - point b - point c := by ring1
      _ = (point a + point b + point c) - point b - point c := by rw [entire, sum]
      _ = _ := by ring1
  exact ⟨exit, unit, fun index => by
    rcases cyclic_positions a index with rfl | rfl | rfl
    · exact tip
    · exact first
    · exact last⟩

end Crossing

end Purelib.Geometry.Surfaces.Triangulation.AffineCut
