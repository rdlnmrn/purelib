module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Triangular linear zero sections

When one vertex is on the other side from the remaining three, the
linear zero section has one corner on each incident edge of that vertex.
Every zero point has exact convex coordinates at these three corners.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

set_option genInjectivity false in
/-- The signs of a triangular section, with the isolated negative vertex first. -/
public structure TriangleSection (values : Fin 4 → Rational) : Prop where
  /-- The original value at the isolated vertex is negative. -/
  negative : values 0 < 0
  /-- The original value at each of the other three vertices is positive. -/
  positive : ∀ index : Fin 3, 0 < values index.succ

namespace TriangleSection

/-- Use the same triangular section through the negated vertex values when its apex is positive. -/
public theorem ofPositiveApex {values : Fin 4 → Rational}
    (positive : 0 < values 0) (negative : ∀ index : Fin 3, values index.succ < 0) :
    TriangleSection (fun index => -values index) := by
  constructor
  · have sign := Arithmetic.neg_lt_neg_direct positive
    rewrite [neg_zero] at sign
    exact sign
  · intro index
    have sign := Arithmetic.neg_lt_neg_direct (negative index)
    rewrite [neg_zero] at sign
    exact sign

/-- A section presented through negated values has a positive original apex. -/
public theorem apex_positive {values : Fin 4 → Rational}
    (cut : TriangleSection (fun index => -values index)) : 0 < values 0 := by
  have sign := Arithmetic.neg_lt_neg_direct cut.negative
  rewrite [neg_zero, neg_neg] at sign
  exact sign

/-- The three other vertices of a positive-apex section have negative original values. -/
public theorem tail_negative {values : Fin 4 → Rational}
    (cut : TriangleSection (fun index => -values index)) (index : Fin 3) : values index.succ < 0 := by
  have sign := Arithmetic.neg_lt_neg_direct (cut.positive index)
  rewrite [neg_zero, neg_neg] at sign
  exact sign

/-- The original labels distinguish the first vertex from the remaining three. -/
private def labels (index : Fin 4) : Bool := decide (index.val ≠ 0)

/-- Original successor indices label vertices on the true face. -/
private theorem label_succ (index : Fin 3) : labels index.succ = true :=
  decide_eq_true (Nat.succ_ne_zero index.val)

/-- The three original sign-changing edge crossings, indexed by their positive endpoints. -/
public def corner {values : Fin 4 → Rational} (cut : TriangleSection values) (index : Fin 3) : Barycentric :=
  Fiber.affineEdgePoint (labels := labels) 0 index.succ (by decide) (label_succ index) values
    cut.negative (cut.positive index)

/-- The original affine interpolant vanishes at each generated corner. -/
public theorem corner_zero {values : Fin 4 → Rational} (cut : TriangleSection values) (index : Fin 3) :
    (cut.corner index).affine values = 0 :=
  Fiber.affineEdgePoint_eval 0 index.succ (by decide : labels 0 = false) (label_succ index) values
    cut.negative (cut.positive index)

/-- A section corner keeps the two exact barycentric weights of its original edge root. -/
public theorem corner_weight {values : Fin 4 → Rational} (cut : TriangleSection values)
    (crossing : Fin 3) (index : Fin 4) :
    let time := -(values 0) / (values crossing.succ - values 0)
    (cut.corner crossing).weight index =
      (if index = 0 then (1 - time) else 0) + (if index = crossing.succ then time else 0) :=
  Fiber.affineEdgePoint_weight 0 crossing.succ (by decide : labels 0 = false) (label_succ crossing) values
    cut.negative (cut.positive crossing) index

/-- The original negative value has positive magnitude. -/
private theorem negative_magnitude {value : Rational} (negative : value < 0) : 0 < -value := by
  have positive := Arithmetic.neg_lt_neg_direct negative
  rewrite [neg_zero] at positive
  exact positive

/-- The convex coefficients of a zero point at the original three section corners. -/
public abbrev Coordinates {values : Fin 4 → Rational} (cut : TriangleSection values) (point : Barycentric) : Type :=
  { weights : Fin 3 → Rational // (∀ index, 0 ≤ weights index) ∧ sumFin weights = 1 ∧
    ∀ index : Fin 4, sumFin (fun crossing => weights crossing * (cut.corner crossing).weight index) =
      point.weight index }

/-- Scaling a tail weight by the inverse edge clock preserves its contribution at the original tail vertex. -/
private theorem scale_clock (weight gap magnitude : Rational) (gapPositive : 0 < gap)
    (magnitudePositive : 0 < magnitude) : (weight * gap / magnitude) * (magnitude / gap) = weight := by
  rewrite [Fraction.Field.div_mul_div_direct]
  apply Fraction.Field.mul_right_cancel_of_ne (c := magnitude * gap)
    (Fraction.Field.mul_ne_zero_direct magnitudePositive.ne' gapPositive.ne')
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _
    (Fraction.Field.mul_ne_zero_direct magnitudePositive.ne' gapPositive.ne')]
  ring1

/-- Locate the zero point in the generated triangle and retain the original three convex coordinates. -/
public def locate {values : Fin 4 → Rational} (cut : TriangleSection values) (point : Barycentric)
    (zero : point.affine values = 0) : cut.Coordinates point := by
  let magnitude := -(values 0)
  have magnitudePositive := negative_magnitude cut.negative
  let gap := fun index : Fin 3 => values index.succ + magnitude
  have gapPositive (index : Fin 3) : 0 < gap index :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (cut.positive index) magnitudePositive.le
  let weights := fun index : Fin 3 => point.weight index.succ * gap index / magnitude
  have nonnegative (index : Fin 3) : 0 ≤ weights index :=
    Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (point.nonnegative _) (gapPositive index).le)
      magnitudePositive.le
  have tailTotal : point.weight 0 + sumFin (fun index : Fin 3 => point.weight index.succ) = 1 :=
    (sumFin_succ point.weight).symm.trans point.total
  have tailReading :
      sumFin (fun index : Fin 3 => point.weight index.succ * values index.succ) = point.weight 0 * magnitude := by
    change sumFin (fun index => point.weight index * values index) = 0 at zero
    rewrite [sumFin_succ] at zero
    calc
      _ = (point.weight 0 * values 0 +
          sumFin (fun index : Fin 3 => point.weight index.succ * values index.succ)) - point.weight 0 * values 0 :=
        by ring1
      _ = 0 - point.weight 0 * values 0 := congrArg (fun value : Rational => value - point.weight 0 * values 0) zero
      _ = _ := by dsimp only [magnitude]; ring1
  have total : sumFin weights = 1 := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := magnitude) magnitudePositive.ne'
    rewrite [← sumFin_mul_right, one_mul]
    calc
      _ = sumFin (fun index : Fin 3 => point.weight index.succ * gap index) := sumFin_congr
        (fun index => Fraction.Field.div_mul_cancel_of_ne _ _ magnitudePositive.ne')
      _ = sumFin (fun index : Fin 3 => point.weight index.succ * values index.succ +
            point.weight index.succ * magnitude) := by
        apply sumFin_congr
        intro index
        dsimp only [gap]
        ring1
      _ = point.weight 0 * magnitude + sumFin (fun index : Fin 3 => point.weight index.succ) * magnitude := by
        rewrite [sumFin_add, tailReading, sumFin_mul_right]
        rfl
      _ = (point.weight 0 + sumFin (fun index : Fin 3 => point.weight index.succ)) * magnitude := by ring1
      _ = _ := by rewrite [tailTotal, one_mul]; rfl
  have readClock (crossing : Fin 3) (index : Fin 4) :
      (cut.corner crossing).weight index =
        (if index = 0 then 1 - magnitude / gap crossing else 0) +
          (if index = crossing.succ then magnitude / gap crossing else 0) := by
    rewrite [cut.corner_weight]
    have gap_eq : values crossing.succ - values 0 = gap crossing := by dsimp only [gap, magnitude]; ring1
    rewrite [gap_eq]
    rfl
  have readTail (crossing : Fin 3) :
      weights crossing * (magnitude / gap crossing) = point.weight crossing.succ :=
    scale_clock _ _ _ (gapPositive crossing) magnitudePositive
  refine ⟨weights, nonnegative, total, fun index => ?_⟩
  refine Fin.cases ?_ (fun selected => ?_) index
  · calc
      _ = sumFin (fun crossing : Fin 3 => weights crossing - point.weight crossing.succ) := by
        apply sumFin_congr
        intro crossing
        have distinct : (0 : Fin 4) ≠ crossing.succ := fun same =>
          Nat.succ_ne_zero crossing.val (congrArg Fin.val same).symm
        rewrite [readClock, ite_eq_left rfl, ite_eq_right distinct, add_zero]
        calc
          _ = weights crossing - weights crossing * (magnitude / gap crossing) := by ring1
          _ = _ := congrArg (fun value : Rational => weights crossing - value) (readTail crossing)
      _ = 1 - sumFin (fun crossing : Fin 3 => point.weight crossing.succ) := by
        rewrite [sumFin_sub, total]
        rfl
      _ = _ := by
        rewrite [← tailTotal]
        ring1
  · calc
      _ = sumFin (fun crossing : Fin 3 =>
          if crossing = selected then point.weight crossing.succ else 0) := by
        apply sumFin_congr
        intro crossing
        have notFirst : selected.succ ≠ (0 : Fin 4) := fun same =>
          Nat.succ_ne_zero selected.val (congrArg Fin.val same)
        rewrite [readClock, ite_eq_right notFirst, zero_add]
        by_cases same : crossing = selected
        · rewrite [same, ite_eq_left rfl, ite_eq_left rfl]
          exact readTail selected
        · have different : selected.succ ≠ crossing.succ := fun equal =>
            same (Fin.ext (Nat.succ.inj (congrArg Fin.val equal)).symm)
          rewrite [ite_eq_right different, ite_eq_right same]
          exact mul_zero _
      _ = _ := sumFin_ite_eq selected (fun crossing : Fin 3 => point.weight crossing.succ)

/-- A tetrahedral point covered by the original three crossing corners is a linear zero. -/
public theorem affine_zero_of_coordinates {values : Fin 4 → Rational} (cut : TriangleSection values)
    (point : Barycentric) (coordinates : cut.Coordinates point) : point.affine values = 0 := by
  change sumFin (fun index => point.weight index * values index) = 0
  calc
    _ = sumFin (fun index =>
        sumFin (fun crossing => coordinates.val crossing * (cut.corner crossing).weight index) * values index) :=
      sumFin_congr (fun index =>
        congrArg (fun weight : Rational => weight * values index) (coordinates.property.2.2 index).symm)
    _ = sumFin (fun index => sumFin (fun crossing =>
        coordinates.val crossing * ((cut.corner crossing).weight index * values index))) := by
      apply sumFin_congr
      intro index
      rewrite [← sumFin_mul_right]
      exact sumFin_congr (fun _ => mul_assoc _ _ _)
    _ = sumFin (fun crossing => sumFin (fun index =>
        coordinates.val crossing * ((cut.corner crossing).weight index * values index))) :=
      sumFin_swap _
    _ = sumFin (fun _ : Fin 3 => (0 : Rational)) := by
      apply sumFin_congr
      intro crossing
      rewrite [sumFin_mul_left]
      change coordinates.val crossing * (cut.corner crossing).affine values = 0
      rewrite [cut.corner_zero]
      exact mul_zero _
    _ = _ := sumFin_zero

/-- Negating every original vertex value negates the affine reading at the same point. -/
private theorem affine_neg (point : Barycentric) (values : Fin 4 → Rational) :
    point.affine (fun index => -values index) = -point.affine values := by
  change sumFin (fun index => point.weight index * -values index) = _
  calc
    _ = sumFin (fun index => -(point.weight index * values index)) :=
      sumFin_congr (fun _ => mul_neg _ _)
    _ = _ := sumFin_neg _

/-- Locate every zero of the original interpolant in the positive-apex section. -/
public def locatePositiveApex {values : Fin 4 → Rational}
    (cut : TriangleSection (fun index => -values index)) (point : Barycentric)
    (zero : point.affine values = 0) : cut.Coordinates point :=
  cut.locate point ((affine_neg point values).trans ((congrArg Neg.neg zero).trans neg_zero))

/-- The positive-apex section coordinates certify a zero of the original interpolant. -/
public theorem affine_zero_of_positive_coordinates {values : Fin 4 → Rational}
    (cut : TriangleSection (fun index => -values index)) (point : Barycentric)
    (coordinates : cut.Coordinates point) : point.affine values = 0 := by
  have negative := (affine_neg point values).symm.trans (cut.affine_zero_of_coordinates point coordinates)
  exact ((neg_neg (point.affine values)).symm.trans (congrArg Neg.neg negative)).trans neg_zero

end TriangleSection

end Purelib.Geometry.Space.Tetrahedron
