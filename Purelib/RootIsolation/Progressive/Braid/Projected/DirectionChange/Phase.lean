module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.AlgebraicReading
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Inverse
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-! # The exact phase of an original algebraic pair crossing

The positive endpoint gaps come from the two actual ordered root boxes.
Their same-stage ratio is the exact affine crossing parameter of the
retained samples, and the original crossing window encloses every stage.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation
open AlgebraicReading (projectedGap)

set_option genInjectivity false in
/-- The two actual retained input streams and their original endpoint gap caches for one crossing. -/
public structure Crossing.Phase {first last : Rational} {leftBox rightBox : Box}
    (_crossing : Crossing first last leftBox rightBox) (left right : AlgebraicReading) where
  /-- The left readback belongs to its original owner at every stage. -/
  leftInside : ∀ index, leftBox.Contains (left.sample index)
  /-- The right readback belongs to its original owner at every stage. -/
  rightInside : ∀ index, rightBox.Contains (right.sample index)
  /-- The exact positive gap sidecar at the first chart. -/
  initial : {value : AlgebraicReading // value = projectedGap first left right}
  /-- The exact positive gap sidecar at the last chart in its reversed order. -/
  final : {value : AlgebraicReading // value = projectedGap last right left}
  /-- The total denominator uses the same retained two gap streams. -/
  total : {value : GeometricApproximation //
    value = initial.val.2.residual.source.add final.val.2.residual.source}

/-- Build one phase from the literal original ordered pair and its two retained input streams. -/
public def Crossing.phase {first last : Rational} {leftBox rightBox : Box}
    (crossing : Crossing first last leftBox rightBox) (left right : AlgebraicReading)
    (leftInside : ∀ index, leftBox.Contains (left.sample index))
    (rightInside : ∀ index, rightBox.Contains (right.sample index)) : crossing.Phase left right :=
  let a := projectedGap first left right
  let b := projectedGap last right left
  ⟨leftInside, rightInside, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨a.2.residual.source.add b.2.residual.source, rfl⟩⟩

namespace Crossing.Phase

variable {first last : Rational} {leftBox rightBox : Box} {crossing : Crossing first last leftBox rightBox}
  {left right : AlgebraicReading}

/-- Read the first endpoint gap from the exact original pair at the specified stage. -/
public theorem initial_sample (phase : crossing.Phase left right) (index : Nat) :
    phase.initial.val.sample index = (⟨readingGap first (left.sample index) (right.sample index), 0⟩ : Canonical) :=
  (congrArg (fun reading : AlgebraicReading => reading.sample index) phase.initial.property).trans
    (AlgebraicReading.projectedGap_sample first left right index)

/-- Read the reversed last endpoint gap from the exact original pair at the same stage. -/
public theorem final_sample (phase : crossing.Phase left right) (index : Nat) :
    phase.final.val.sample index = (⟨readingGap last (right.sample index) (left.sample index), 0⟩ : Canonical) :=
  (congrArg (fun reading : AlgebraicReading => reading.sample index) phase.final.property).trans
    (AlgebraicReading.projectedGap_sample last right left index)

/-- The first projected endpoints give a positive lower bound for every real first gap sample. -/
public theorem initial_floor (phase : crossing.Phase left right) (index : Nat) :
    AlgebraicReading.gapFloor first leftBox rightBox ≤ (phase.initial.val.sample index).re := by
  rw [phase.initial.property]
  exact AlgebraicReading.projectedGap_floor first left right leftBox rightBox index
    (phase.leftInside index) (phase.rightInside index)

/-- The opposite last projected endpoints give a positive lower bound for every reversed final gap sample. -/
public theorem final_floor (phase : crossing.Phase left right) (index : Nat) :
    AlgebraicReading.gapFloor last rightBox leftBox ≤ (phase.final.val.sample index).re := by
  rw [phase.final.property]
  exact AlgebraicReading.projectedGap_floor last right left rightBox leftBox index
    (phase.rightInside index) (phase.leftInside index)

/-- The two original box gaps give the denominator's uniform strict lower bound. -/
@[expose] public def floor (_phase : crossing.Phase left right) : Rational :=
  AlgebraicReading.gapFloor first leftBox rightBox + AlgebraicReading.gapFloor last rightBox leftBox

/-- Both endpoint orders pay the same original denominator floor. -/
public theorem floor_pos (phase : crossing.Phase left right) : 0 < phase.floor :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct
    (AlgebraicReading.gapFloor_pos crossing.inversion.initial)
    (AlgebraicReading.gapFloor_pos crossing.inversion.final).le

/-- The retained total at a stage is the sum of the original two gap readings. -/
public theorem total_sample (phase : crossing.Phase left right) (index : Nat) :
    phase.total.val.sample index =
      (⟨readingGap first (left.sample index) (right.sample index) +
        readingGap last (right.sample index) (left.sample index), 0⟩ : Canonical) := by
  rw [phase.total.property, GeometricApproximation.add_sample]
  change phase.initial.val.sample index + phase.final.val.sample index = _
  rw [phase.initial_sample, phase.final_sample]
  apply Basic.ext
  · rfl
  · change (0 : Rational) + 0 = 0
    ring1

/-- The retained real sum never approaches zero on the same original root streams. -/
public theorem total_floor (phase : crossing.Phase left right) (index : Nat) :
    phase.floor ≤ (phase.total.val.sample index).re := by
  rw [phase.total.property, GeometricApproximation.add_sample, Basic.add_re]
  exact Arithmetic.add_le_add_direct (phase.initial_floor index) (phase.final_floor index)

/-- The square of the original floor pays the total's quadrance at every original stage. -/
public theorem total_norm (phase : crossing.Phase left right) (index : Nat) :
    phase.floor ^ 2 ≤ normSq (phase.total.val.sample index) := by
  have paid := Data.Rat.Bounds.Square.sq_le_sq_of_nonneg (phase.total_floor index)
    phase.floor_pos.le (phase.floor_pos.le.trans (phase.total_floor index))
  rw [phase.total_sample] at paid ⊢
  exact paid.trans_eq (by unfold normSq; ring1)

/-- The exact phase stream uses one inverse of the paid total, with the original numerator samples. -/
@[expose] public def source (phase : crossing.Phase left right) : GeometricApproximation :=
  phase.initial.val.2.residual.source.mul (phase.total.val.inverse (phase.floor ^ 2)
    ((Arithmetic.mul_pos_direct phase.floor_pos phase.floor_pos).trans_eq (by ring1)) phase.total_norm)

/-- Retain the original phase as the coherent name of its literal geometric program. -/
@[expose] public def value (phase : crossing.Phase left right) : CoherentNamed :=
  CoherentNamed.ofApproximation phase.source.toApproximation

/-- Multiplication and inversion on real Gaussian coordinates compute the exact rational quotient. -/
private theorem real_quotient (numerator denominator : Rational) (nonzero : denominator ≠ 0) :
    (⟨numerator, 0⟩ : Canonical) * (⟨denominator, 0⟩ : Canonical)⁻¹ = (⟨numerator / denominator, 0⟩ : Canonical) := by
  rw [Data.Gaussian.Field.inv_eq]
  have norm : normSq (⟨denominator, 0⟩ : Canonical) = denominator * denominator := by
    unfold normSq
    ring1
  have quotient : denominator / (denominator * denominator) = 1 / denominator :=
    (congrArg (fun x : Rational => x / (denominator * denominator)) (by ring1 : denominator = denominator * 1)).trans
      (Fraction.Field.mul_div_mul_left_direct denominator 1 denominator nonzero)
  apply Basic.ext
  · rw [Basic.mul_re]
    change numerator * (denominator / normSq (⟨denominator, 0⟩ : Canonical)) -
      0 * (-(0 : Rational) / normSq (⟨denominator, 0⟩ : Canonical)) = numerator / denominator
    rw [norm, quotient, Fraction.Field.div_eq_mul_inv_direct 1 denominator,
      Fraction.Field.div_eq_mul_inv_direct numerator denominator]
    ring1
  · rw [Basic.mul_im]
    change numerator * (-(0 : Rational) / normSq (⟨denominator, 0⟩ : Canonical)) +
      0 * (denominator / normSq (⟨denominator, 0⟩ : Canonical)) = (0 : Rational)
    rw [show -(0 : Rational) = 0 by ring1, Fraction.Field.zero_div_direct]
    ring1

/-- The original phase stream computes the literal affine crossing parameter at the same two root samples. -/
public theorem sample (phase : crossing.Phase left right) (index : Nat) :
    phase.source.sample index = (⟨crossingParameter first last (left.sample index) (right.sample index), 0⟩ :
      Canonical) := by
  have positive := phase.floor_pos.trans_le (phase.total_floor index)
  rw [phase.total_sample] at positive
  unfold source
  rw [GeometricApproximation.mul_sample, GeometricApproximation.inverse_sample]
  change phase.initial.val.sample index * (phase.total.val.sample index)⁻¹ = _
  rw [phase.initial_sample, phase.total_sample]
  exact real_quotient _ _ positive.ne'

/-- All computed phase samples belong to the same original pair window. -/
public theorem window (phase : crossing.Phase left right) (index : Nat) :
    crossing.window.Contains (phase.source.sample index).re := by
  rw [phase.sample, crossing.window_eq]
  exact crossing.inversion.window_contains (phase.leftInside index) (phase.rightInside index)

end Crossing.Phase

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
