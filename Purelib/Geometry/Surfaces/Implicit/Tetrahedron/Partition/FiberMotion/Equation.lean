module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Approximation
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint
-- Identify the exact mixed branch and preserved tetrahedron of the original finite motion.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Equation
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Productive motion of an original rational affine section point -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint_re)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location CheckedFaces locate)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (Inspection)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}

/-- The retained interpolant zero selects the actual mixed inspection of this original location. -/
private abbrev linearCrossing (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) {point : Fin 3 → Rational}
    (location : Location partition point) (zero : volume.affineValue location = 0) :
    (volume.inspectionAt location).CrossingAt location.2.barycentric :=
  (volume.inspectionAt location).locateLinearCrossing
    (ready location.1 location.2.index) location.2.barycentric zero

/-- A forward sample of an exact original affine zero pays the original equation residual at that same sample. -/
public theorem moveLocation_residual_le (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) {point : Fin 3 → Rational}
    (location : Location partition point) (zero : volume.affineValue location = 0) (depth : Nat) :
    Fraction.abs (equation.eval (volume.moveLocation ready location depth)) ≤
      (1 / 2 : Rational) ^ depth *
        (((volume.get location.1).get location.2.index).locateLinearCrossing
          (ready location.1 location.2.index) location.2.barycentric zero).attempt.slopeMagnitude := by
  let tetrahedron := volume.inspectionAt location
  let barycentric := location.2.barycentric
  let proof := volume.linearCrossing ready location zero
  let member := proof.mixed
  let crossing := crossingAtMixed tetrahedron (ready location.1 location.2.index) barycentric member
  let child := partition.leaves.get location.1
  let moved := volume.moveLocation ready location depth
  have positioned : (crossing.move depth).position (child.tetrahedronVertices location.2.index) =
      ⟨moved 0, moved 1, moved 2⟩ := by
    change (crossing.move depth).position (child.tetrahedronVertices location.2.index) =
      ⟨(locationMotion false volume ready location depth).1 0, (locationMotion false volume ready location depth).1 1,
        (locationMotion false volume ready location depth).1 2⟩
    unfold locationMotion
    dsimp only
    rw [dite_eq_left member]
    exact child.tetrahedron_position_eq location.2.index (crossing.move depth)
  have agree : crossing.attempt.slopeMagnitude = proof.attempt.slopeMagnitude := by
    have same : Inspection.mixed tetrahedron.readings crossing.attempt =
        Inspection.mixed tetrahedron.readings proof.attempt :=
      crossing.original.symm.trans proof.original
    exact congrArg (fun current : Inspection equation child location.2.index =>
      match current with
      | .mixed _ attempt => attempt.slopeMagnitude
      | .oneSide .. | .gridZero .. => 0) same
  rw [← spatialEval_coordinates equation moved, ← positioned]
  exact (crossing.move_residual_le zero depth).trans_eq
    (congrArg (fun factor => (1 / 2 : Rational) ^ depth * factor) agree)

namespace MotionModulus

variable {volume : SectionVolume equation partition}

/-- The finite forward images of an exact original affine zero form a productive zero of the original equation.

Each synchronized stage evaluates the original polynomial on exactly
the same Cartesian samples as the forward motion. The original mixed
inspection's secant ceiling supplies the uniform squared residual scale.
-/
public def moveZero (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point)
    (zero : volume.affineValue (locate partition proper point inside) = 0) :
    PointApproximation box equation := by
  let origin := locate partition proper point inside
  let crossing := volume.linearCrossing ready origin zero
  let slope := crossing.attempt.slopeMagnitude
  let coordinate := saved.moveApproximation ready proper point inside
  let observed := fun depth => (volume.movePoint ready proper point inside depth).val
  have samples (depth : Nat) (axis : Fin 3) : ((coordinate axis).sample depth).re = observed depth axis := by
    unfold coordinate
    rw [saved.moveApproximation_sample ready proper point inside axis depth, realPoint_re]
  refine ⟨coordinate, ?_, fun depth => equation.eval (observed depth), ?_,
    slope ^ 2, Arithmetic.sq_nonneg_direct _, ?_⟩
  · intro depth axis
    change (box.axis axis).Contains ((coordinate axis).sample depth).re
    rw [samples]
    exact (volume.movePoint ready proper point inside depth).property axis
  · intro depth
    exact equation.eval_congr _ _ (fun axis => (samples depth axis).symm)
  · intro depth
    have localBound := volume.moveLocation_residual_le ready origin zero depth
    have bound : Fraction.abs (equation.eval (observed depth)) ≤ (1 / 2 : Rational) ^ depth * slope := localBound
    have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) bound 2
    rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct, ← pow_mul, Nat.mul_comm depth 2, pow_mul,
      show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide +kernel, Fraction.Field.mul_comm] at squared
    rw [quarterRadius_eq_mul_pow]
    exact squared

attribute [local irreducible] Inspection.CrossingAt.rootMargin Inspection.CrossingAt.unmove
  Inspection.CrossingAt.move crossingAtMixed in
/-- The same uniform rate pays the original affine residual of a moved exact polynomial zero. -/
public theorem unmoveLocation_affine_residual_le (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) {point : Fin 3 → Rational}
    (location : Location partition point) (zero : equation.eval point = 0) (depth : Nat) :
    Fraction.abs (volume.affineValue (volume.unmoveLocated ready location depth)) ≤
      ((1 / 2 : Rational) ^ depth * saved.factor) * (2 * volume.vertexMagnitude location.1 location.2.index) := by
  let inspection := volume.inspectionAt location
  let barycentric := location.2.barycentric
  let child := partition.leaves.get location.1
  let values := inspection.readings.value
  let cap := volume.vertexMagnitude location.1 location.2.index
  let dyadic := (1 / 2 : Rational) ^ depth
  have exactZero : spatialEval equation (barycentric.position (child.tetrahedronVertices location.2.index)) = 0 :=
    (congrArg (spatialEval equation) location.2.readback).trans ((spatialEval_coordinates equation point).trans zero)
  have near : Fraction.abs (spatialEval equation (barycentric.position (child.tetrahedronVertices location.2.index))) <
      inspection.clearance := by
    rw [exactZero, show Fraction.abs (0 : Rational) = 0 by decide +kernel]
    exact inspection.clearance_pos (ready location.1 location.2.index)
  let original := inspection.locateCrossing (ready location.1 location.2.index) barycentric near
  let crossing := crossingAtMixed inspection (ready location.1 location.2.index) barycentric original.mixed
  let first := crossing.fiber.first.affine values
  let last := crossing.fiber.last.affine values
  have left := crossing.fiber.first.affine_abs_le values cap
    (volume.abs_value_le_vertexMagnitude location.1 location.2.index)
  have right := crossing.fiber.last.affine_abs_le values cap
    (volume.abs_value_le_vertexMagnitude location.1 location.2.index)
  have span : Fraction.abs (last - first) ≤ 2 * cap := by
    have added := Bounds.Abs.abs_add_le_direct last (-first)
    rw [show last + -first = last - first by ring1, Bounds.Abs.abs_neg_direct] at added
    exact (added.trans (Arithmetic.add_le_add_direct right left)).trans_eq (by ring1)
  have widthNonnegative : 0 ≤ dyadic := Arithmetic.pow_nonneg_direct (by decide +kernel) depth
  have scaleNonnegative : 0 ≤ dyadic / crossing.rootMargin :=
    Field.div_nonneg_direct widthNonnegative crossing.rootMargin_pos.le
  have capNonnegative : 0 ≤ 2 * cap := Arithmetic.mul_nonneg_direct (by decide +kernel)
    (volume.vertexMagnitude_nonneg location.1 location.2.index)
  have scaled : dyadic / crossing.rootMargin ≤ dyadic * saved.factor := by
    have form : dyadic / crossing.rootMargin = dyadic * (1 / crossing.rootMargin) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      rw [Fraction.Field.one_mul]
    exact form.trans_le (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (saved.inverse_le location.1 location.2.index crossing) widthNonnegative)
  change Fraction.abs (volume.affineValue (locationMotion true volume ready location depth).2) ≤ _
  unfold locationMotion
  dsimp only
  rw [dite_eq_left original.mixed]
  change Fraction.abs ((crossing.unmove depth).affine values) ≤ _
  have residual := crossing.unmove_affine_residual_le exactZero depth
  exact residual.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct span scaleNonnegative).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct scaled capNonnegative))

/-- The affine residual bound holds when the inverse image is localized afresh in the whole partition.

The original containing tetrahedron supplies the estimate. Checked
seams identify its affine reading with the actual relocalized reading.
-/
public theorem unmovePoint_affine_residual_le (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (point : Fin 3 → Rational) (inside : box.Contains point) (zero : equation.eval point = 0) (depth : Nat) :
    let origin := locate partition proper point inside
    let moved := volume.unmovePoint ready proper point inside depth
    let located := locate partition proper moved.val moved.property
    Fraction.abs (volume.affineValue located) ≤
      ((1 / 2 : Rational) ^ depth * saved.factor) * (2 * volume.vertexMagnitude origin.1 origin.2.index) := by
  let origin := locate partition proper point inside
  let moved := volume.unmovePoint ready proper point inside depth
  let located := locate partition proper moved.val moved.property
  have read := volume.affineValue_agrees faces proper located (volume.unmoveLocated ready origin depth)
  exact (congrArg Fraction.abs read).trans_le (saved.unmoveLocation_affine_residual_le ready origin zero depth)

end MotionModulus

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
