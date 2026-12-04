module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
-- The formal partials reduce the literal sparse height of the original chart.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Directed original level curve of the polynomial height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment environment_zero environment_one)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate

/-- The exact coordinate partial of an original linear coordinate polynomial. -/
private theorem atom_partial (direction axis : Fin 2) (values : Fin 2 → Rational) :
    ((Sparse.atom axis : Sparse Rational 2).derivative direction).eval values =
      if direction = axis then 1 else 0 := by
  have casesTwo : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  rcases casesTwo direction with rfl | rfl <;> rcases casesTwo axis with rfl | rfl <;>
    rw [Sparse.atom, Sparse.eval_partial_ofTerms]
  · change (⟨Monomial.zero 2, 1⟩ : Term Rational 2).eval values + 0 = 1
    rw [Term.eval, Monomial.eval_zero]
    ring1
  · change (⟨Monomial.atom 2 1, 0⟩ : Term Rational 2).eval values + 0 = 0
    unfold Term.eval
    ring1
  · change (⟨Monomial.atom 2 0, 0⟩ : Term Rational 2).eval values + 0 = 0
    unfold Term.eval
    ring1
  · change (⟨Monomial.zero 2, 1⟩ : Term Rational 2).eval values + 0 = 1
    rw [Term.eval, Monomial.eval_zero]
    ring1

/-- The true formal graph slope supplies both polynomial partials in the original transverse order. -/
public theorem slope_eq (point : Point Rational) :
    polynomialSlope height point = ⟨2 * point.x * (1 + point.y), point.x ^ 2⟩ := by
  apply Point.ext <;> dsimp only [polynomialSlope, height] <;>
    simp only [-eq_self, -iff_self, Sparse.eval_partial_mul, Sparse.eval_partial_add, Sparse.eval_partial_constant,
      Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant, atom_partial, Sparse.eval_atom, environment_zero,
      environment_one, ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide +kernel : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)] <;> ring1

/-- The original level half has this exact rational ordinate at a positive horizontal coordinate. -/
@[expose] public def levelPoint (x : Rational) : Point Rational := ⟨x, (1 / 2) / (x * x) - 1⟩

/-- The rational arc lies exactly at the literal original height cut. -/
public theorem levelPoint_height {x : Rational} (positive : 0 < x) :
    fiber (levelPoint x).y x = 1 / 2 := by
  have square := Arithmetic.mul_pos_direct positive positive
  have factor : 1 + (levelPoint x).y = (1 / 2) / (x * x) := by dsimp only [levelPoint]; ring1
  rw [fiber, factor, Fraction.Field.mul_comm (x * x)]
  exact Fraction.Field.div_mul_cancel_of_ne (1 / 2) (x * x) square.ne'

/-- On the retained inner side of the bottom meet, the rational arc stays in the original chart. -/
public theorem levelPoint_trimmed {x : Rational} (inside : crossingSpan.Contains x) (below : fiber 0 x ≤ 1 / 2) :
    Trimmed (polynomialPosition height 2 (levelPoint x)) := by
  have xPositive := (show (0 : Rational) < 1 / 2 by decide +kernel).trans_le inside.1
  have squarePositive := Arithmetic.mul_pos_direct xPositive xPositive
  have first : x * x ≤ 1 / 2 := (show x * x = fiber 0 x by unfold fiber; ring1).trans_le below
  have last : (1 / 4 : Rational) ≤ x * x :=
    (show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct inside.1 inside.1 (by decide +kernel) xPositive.le)
  have yNonnegative : 0 ≤ (levelPoint x).y := by
    apply Arithmetic.sub_nonneg_direct
    exact (Field.le_div_iff_pos squarePositive).mpr ((show (1 : Rational) * (x * x) = x * x by ring1).trans_le first)
  have yUpper : (levelPoint x).y ≤ 1 := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct last (show (0 : Rational) ≤ 2 by decide +kernel)
    have divided : (1 / 2 : Rational) / (x * x) ≤ 2 :=
      (Field.div_le_iff_pos squarePositive).mpr
        ((show (1 / 2 : Rational) = 2 * (1 / 4) by decide +kernel).trans_le scaled)
    exact (Arithmetic.sub_le_sub_right_direct divided 1).trans_eq (by decide +kernel)
  apply (trimmed_position _).mpr
  exact ⟨⟨xPositive.le, inside.2, yNonnegative, yUpper⟩, (levelPoint_height xPositive).le⟩

/-- The true directed outgoing ray follows the original level curve with ascending ordinate. -/
@[expose] public def levelRay (point : Point Rational) : Point Rational := ⟨-(point.x / 2), 1 + point.y⟩

/-- The bottom side of the original positively oriented parameter domain runs to the right. -/
@[expose] public def bottomRay : Point Rational := ⟨1, 0⟩

/-- Lift a directed original chart tangent with the same exact polynomial first derivatives. -/
public def liftRay (point direction : Point Rational) : Vector3 Rational :=
  let slope := polynomialSlope height point
  (Vector3.scale direction.x (tangentX slope)).add (Vector3.scale direction.y (tangentY slope))

/-- The level ray lifts to an exactly horizontal ambient tangent of the original polynomial graph.

In particular this tangent is in the trim plane at every original level
point. No choice of a rational meet is required to read the ray.
-/
public theorem levelRay_lift (point : Point Rational) :
    liftRay point (levelRay point) = ⟨-(point.x / 2), 1 + point.y, 0⟩ := by
  rw [liftRay, slope_eq]
  have compensation : (point.x / 2) * 2 = point.x :=
    Fraction.Field.div_mul_cancel_of_ne point.x 2 (by decide +kernel)
  apply Vector3.ext <;>
    dsimp only [levelRay, Vector3.scale, Vector3.add, tangentX, tangentY]
  · ring1
  · ring1
  · calc
      _ = -(point.x / 2 * 2) * point.x * (1 + point.y) + point.x ^ 2 * (1 + point.y) := by ring1
      _ = _ := by rw [compensation]; ring1

/-- The bottom arc lifts to the literal physical initial direction of the same graph. -/
public theorem bottomRay_lift (x : Rational) :
    liftRay ⟨x, 0⟩ bottomRay = ⟨1, 0, 2 * x⟩ := by
  rw [liftRay, slope_eq]
  apply Vector3.ext <;> dsimp only [bottomRay, Vector3.scale, Vector3.add, tangentX, tangentY] <;> ring1

/-- The bottom incoming ray and exact ascending level ray make a positive directed parameter corner. -/
public theorem bottom_level_determinant (x : Rational) :
    positionDeterminant bottomRay (levelRay ⟨x, 0⟩) = 1 := by
  dsimp only [positionDeterminant, bottomRay, levelRay]
  ring1

namespace Slab

/-- The closest retained inside endpoint of the actual bottom bracket lies on the exact rational trim arc. -/
public theorem bottomBracket_inner_arc {depth : Nat} (saved : Slab unit depth) :
    Trimmed (polynomialPosition height 2 (levelPoint saved.lower.interval.lower)) := by
  have within := saved.refines.1
  exact levelPoint_trimmed ⟨within.1, saved.lower.interval.valid.trans within.2⟩
    (saved.lower.lower_eq ▸ saved.lower.below)

/-- The true level arc at the retained inside endpoint is above the bottom by at most eight bracket widths.

The strict gap uses the actual nonrational meet. The upper bound uses the
cached sign of the original outside endpoint and the horizontal half-unit floor.
-/
public theorem bottomBracket_arc_gap {depth : Nat} (saved : Slab unit depth) :
    0 < (levelPoint saved.lower.interval.lower).y ∧
      (levelPoint saved.lower.interval.lower).y ≤ 8 * saved.lower.interval.width := by
  let low := saved.lower.interval.lower
  let high := saved.lower.interval.upper
  let ordinate := (levelPoint low).y
  let width := saved.lower.interval.width
  have interval := saved.refines.1
  have lowPositive := (show (0 : Rational) < 1 / 2 by decide +kernel).trans_le interval.1
  have squarePositive := Arithmetic.mul_pos_direct lowPositive lowPositive
  have lowFloor : (1 / 4 : Rational) ≤ low * low :=
    (show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct interval.1 interval.1 (by decide +kernel) lowPositive.le)
  have ordinateNonnegative : 0 ≤ ordinate := ((trimmed_position _).mp saved.bottomBracket_inner_arc).1.2.2.1
  have ordinatePositive : 0 < ordinate := ⟨ordinateNonnegative, fun reverse => by
    have zero := Basic.le_antisymm ordinate 0 reverse ordinateNonnegative
    have level := levelPoint_height lowPositive
    change (levelPoint low).y = 0 at zero
    rw [zero] at level
    exact no_bottom_meet low level⟩
  have targetUpper : (1 / 2 : Rational) ≤ high * high :=
    (show (1 / 2 : Rational) ≤ fiber 0 high from saved.lower.upper_eq ▸ saved.lower.above).trans_eq
      (by unfold fiber; ring1)
  have displacement : ordinate * (low * low) = (1 / 2 : Rational) - low * low := by
    have scaled := Fraction.Field.div_mul_cancel_of_ne (1 / 2) (low * low) squarePositive.ne'
    calc
      _ = ((1 / 2) / (low * low)) * (low * low) - low * low := by
        dsimp only [ordinate, levelPoint]
        ring1
      _ = _ := by rw [scaled]
  have sum : high + low ≤ 2 :=
    (Arithmetic.add_le_add_direct interval.2 (saved.lower.interval.valid.trans interval.2)).trans_eq
      (by decide +kernel)
  have bound : ordinate * (1 / 4 : Rational) ≤ 2 * width := by
    calc
      _ ≤ ordinate * (low * low) := Arithmetic.mul_le_mul_of_nonneg_left_direct lowFloor ordinateNonnegative
      _ = _ := displacement
      _ ≤ high * high - low * low := Arithmetic.sub_le_sub_right_direct targetUpper _
      _ = width * (high + low) := by dsimp only [width, Bounds.width, high, low]; ring1
      _ ≤ width * 2 := Arithmetic.mul_le_mul_of_nonneg_left_direct sum saved.lower.interval.width_nonneg
      _ = _ := by ring1
  refine ⟨ordinatePositive, ?_⟩
  calc
    ordinate = (ordinate * (1 / 4)) * 4 := by
      rw [mul_assoc, show (1 / 4 : Rational) * 4 = 1 by decide +kernel, mul_one]
    _ ≤ (2 * width) * 4 := Arithmetic.mul_le_mul_of_nonneg_right_direct bound (by decide +kernel)
    _ = _ := by ring1

/-- The later bottom bracket refines the exact earlier bracket of the same original fiber. -/
public theorem bottomBracket_refines {earlier later : Nat}
    (first : Slab unit earlier) (last : Slab unit later) (ordered : earlier ≤ later) :
    last.lower.interval.Refines first.lower.interval := by
  have origin : unit.Contains unit.lower := ⟨le_rfl, unit.valid⟩
  have firstRead : first.lower.interval = (bracket unit.lower origin earlier).interval :=
    congrArg (fun value : Bracket (fiber unit.lower) (1 / 2) => value.interval) first.lower_eq
  have lastRead : last.lower.interval = (bracket unit.lower origin later).interval :=
    congrArg (fun value : Bracket (fiber unit.lower) (1 / 2) => value.interval) last.lower_eq
  rw [firstRead, lastRead]
  clear firstRead lastRead first last
  induction ordered with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step predecessor _ nested =>
    unfold bracket
    rw [Bracket.refine_latest_succ]
    have child := (bracket unit.lower origin predecessor).bisect_refines
    exact ⟨nested.1.trans child.1, child.2.trans nested.2⟩

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
