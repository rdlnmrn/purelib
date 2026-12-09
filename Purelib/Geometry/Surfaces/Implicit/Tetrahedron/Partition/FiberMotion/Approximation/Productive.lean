module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Approximation
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Stability
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Scale
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Gaussian.Norm.Coordinates
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.List.OfFn.Basic
public import Purelib.Data.Rat.List.Maximum
public import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Interval.Bounds
import Purelib.Tactic.Ring

/-! # Ambient fiber motions of synchronized productive coordinates -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.MotionModulus

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Scale (abs_le_halfPower)
open Purelib.Data.Gaussian.Norm.Coordinates (re_sub_sq_le_basic_normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open List.Maximum (nonnegativeMaximum le_nonnegativeMaximum_of_mem nonnegativeMaximum_nonneg)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition}

/-- Read the common finite stage of three original Cartesian coordinate streams. -/
@[expose] public def samplePoint (coordinates : Fin 3 → GeometricApproximation) (depth : Nat) :
    Fin 3 → Rational :=
  fun axis => ((coordinates axis).sample depth).re

/-- The square of a dyadic allowance is the existing Gaussian quarter-radius. -/
public theorem dyadic_square (scale : Rational) (depth : Nat) :
    ((1 / 2 : Rational) ^ depth * scale) ^ 2 = quarterRadius (scale ^ 2) depth := by
  rw [quarterRadius_eq_mul_pow, Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq, Fraction.Field.mul_comm]

/-- A readily computed linear rate majorizes the displacement of all original Cartesian readings. -/
@[expose] public def inputRate (coordinates : Fin 3 → GeometricApproximation) : Rational :=
  nonnegativeMaximum (List.ofFn (fun axis => (coordinates axis).errorScale + 1))

/-- Convert the original coordinate's squared tail bound without a square root. -/
public theorem samplePoint_gap (coordinates : Fin 3 → GeometricApproximation)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3) :
    Fraction.abs (samplePoint coordinates later axis - samplePoint coordinates earlier axis) ≤
      (1 / 2 : Rational) ^ earlier * inputRate coordinates := by
  let coordinate := coordinates axis
  have exceeds : coordinate.errorScale + 1 ≤ inputRate coordinates :=
    le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨axis, rfl⟩)
  have paid := (re_sub_sq_le_basic_normSq (coordinate.sample later) (coordinate.sample earlier)).trans
    (coordinate.later_close ordered)
  refine (abs_le_halfPower coordinate.errorScale_nonneg earlier paid).trans ?_
  rw [Fraction.Field.mul_comm (coordinate.errorScale + 1)]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct exceeds
    (Arithmetic.pow_nonneg_direct (by decide +kernel) earlier)

/-- Read the actual original finite motion in the chosen direction and retain its box containment. -/
@[expose] public def directedPoint (backward : Bool) (ready : ∀ leaf, volume.LeafResolved leaf)
    (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point) (depth : Nat) :
    { moved : Fin 3 → Rational // box.Contains moved } :=
  if backward then volume.unmovePoint ready proper point inside depth
  else volume.movePoint ready proper point inside depth

/-- Two different original sample inputs and depths pay the same bound at the earlier depth. -/
public theorem directedPoint_gap (saved : volume.MotionModulus) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    {first last : Fin 3 → Rational} (start : box.Contains first) (finish : box.Contains last)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3)
    (gap : Rational) (nonnegative : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap) :
    Fraction.abs ((directedPoint backward ready proper first start earlier).val axis -
      (directedPoint backward ready proper last finish later).val axis) ≤
      volume.motionSpatialRate ready axis * gap +
        (1 / 2 : Rational) ^ earlier * (volume.motionDepthRate ready axis + saved.spatialRate axis) := by
  let before := (directedPoint backward ready proper first start earlier).val axis
  let common := (directedPoint backward ready proper last finish earlier).val axis
  let after := (directedPoint backward ready proper last finish later).val axis
  let dyadic := (1 / 2 : Rational) ^ earlier
  have spatial : Fraction.abs (before - common) ≤
      volume.motionSpatialRate ready axis * gap + dyadic * volume.motionDepthRate ready axis := by
    cases backward
    · exact volume.movePoint_spatial_gap ready proper faces start finish gap nonnegative close earlier axis
    · exact volume.unmovePoint_spatial_gap ready proper faces start finish gap nonnegative close earlier axis
  have temporal : Fraction.abs (after - common) ≤ dyadic * saved.spatialRate axis := by
    cases backward
    · exact saved.movePoint_gap ready proper last finish ordered axis
    · exact saved.unmovePoint_gap ready proper last finish ordered axis
  change Fraction.abs (before - after) ≤ _
  rw [show before - after = (before - common) + (common - after) by ring1]
  calc
    _ ≤ Fraction.abs (before - common) + Fraction.abs (common - after) := Bounds.Abs.abs_add_le_direct _ _
    _ ≤ _ := Arithmetic.add_le_add_direct spatial
      ((Bounds.Abs.abs_sub_comm_direct _ _).trans_le temporal)
    _ = _ := by ring1

/-- Computing from streams pays both change of input and refinement of the original motion. -/
@[expose] public def productiveCoordinate (saved : volume.MotionModulus) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) (axis : Fin 3) :
    GeometricApproximation := by
  let input := samplePoint coordinates
  let read depth := directedPoint backward ready proper (input depth) (inside depth) depth
  let inputScale := inputRate coordinates
  let spatial := volume.motionSpatialRate ready axis
  let slack := volume.motionDepthRate ready axis
  let depthScale := saved.spatialRate axis
  let allowance := depthScale + spatial * inputScale + slack
  have inputScaleNonnegative : 0 ≤ inputScale := nonnegativeMaximum_nonneg _
  refine {
    sample := fun depth => realPoint ((read depth).val axis)
    errorScale := allowance ^ 2
    errorScale_nonneg := Arithmetic.sq_nonneg_direct _
    later_close := ?_
    centerBound := (box.axis axis).squareBound
    centerBound_nonneg := (Arithmetic.sq_nonneg_direct (box.axis axis).lower).trans
      ((box.axis axis).sq_le_squareBound ⟨Basic.le_refl _, (box.axis axis).valid⟩)
    sample_bounded := fun depth => by
      rw [normSq_realPoint]
      exact (box.axis axis).sq_le_squareBound ((read depth).property axis)
  }
  intro earlier later ordered
  rw [realPoint_sub, normSq_realPoint, ← dyadic_square]
  let dyadic := (1 / 2 : Rational) ^ earlier
  have gapNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) earlier) inputScaleNonnegative
  have moved := directedPoint_gap saved backward ready proper faces (inside earlier) (inside later) ordered axis
    (dyadic * inputScale) gapNonnegative (samplePoint_gap coordinates ordered)
  have sum : Fraction.abs ((read later).val axis - (read earlier).val axis) ≤ dyadic * allowance := by
    rw [Bounds.Abs.abs_sub_comm_direct]
    exact moved.trans_eq (by unfold allowance depthScale spatial slack; ring1)
  have squared := Arithmetic.pow_le_pow_direct
    (Arithmetic.abs_nonneg_direct ((read later).val axis - (read earlier).val axis)) sum 2
  rw [Bounds.Abs.abs_sq_direct] at squared
  exact squared

/-- Move original productive coordinates forward throughout the checked ambient box.

Each displayed stage is the original finite forward map at that stage's
actual rational input. The allowance combines uniform clock refinement
with the Cartesian distance estimate across the original tetrahedra.
-/
@[expose] public def moveProductive (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) : Fin 3 → GeometricApproximation :=
  productiveCoordinate saved false ready proper faces coordinates inside

/-- Apply the original inverse ambient maps to productive coordinates at their unchanged stages. -/
@[expose] public def unmoveProductive (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) : Fin 3 → GeometricApproximation :=
  productiveCoordinate saved true ready proper faces coordinates inside

/-- The forward productive sample uses exactly the original stage and finite forward map. -/
public theorem moveProductive_sample (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) (depth : Nat) (axis : Fin 3) :
    (saved.moveProductive ready proper faces coordinates inside axis).sample depth =
      realPoint ((volume.movePoint ready proper (samplePoint coordinates depth) (inside depth) depth).val axis) :=
  (rfl)

/-- The inverse productive sample uses exactly the original stage and finite inverse map. -/
public theorem unmoveProductive_sample (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) (depth : Nat) (axis : Fin 3) :
    (saved.unmoveProductive ready proper faces coordinates inside axis).sample depth =
      realPoint ((volume.unmovePoint ready proper (samplePoint coordinates depth) (inside depth) depth).val axis) :=
  (rfl)

/-- Every forward productive reading is still in the same original ambient box. -/
public theorem moveProductive_inside (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) (depth : Nat) :
    box.Contains (samplePoint (saved.moveProductive ready proper faces coordinates inside) depth) :=
  (volume.movePoint ready proper (samplePoint coordinates depth) (inside depth) depth).property

/-- Every inverse productive reading is still in the same original ambient box. -/
public theorem unmoveProductive_inside (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) (depth : Nat) :
    box.Contains (samplePoint (saved.unmoveProductive ready proper faces coordinates inside) depth) :=
  (volume.unmovePoint ready proper (samplePoint coordinates depth) (inside depth) depth).property

/-- The forward productive motion followed by its inverse recovers every original real sample. -/
public theorem unmoveProductive_moveProductive (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) (depth : Nat) (axis : Fin 3) :
    let moved := saved.moveProductive ready proper faces coordinates inside
    let within := saved.moveProductive_inside ready proper faces coordinates inside
    samplePoint (saved.unmoveProductive ready proper faces moved within) depth axis =
      samplePoint coordinates depth axis :=
  volume.unmovePoint_movePoint ready proper faces (samplePoint coordinates depth) (inside depth) depth axis

/-- The inverse productive motion followed by the forward motion also recovers every original real sample. -/
public theorem moveProductive_unmoveProductive (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) (depth : Nat) (axis : Fin 3) :
    let moved := saved.unmoveProductive ready proper faces coordinates inside
    let within := saved.unmoveProductive_inside ready proper faces coordinates inside
    samplePoint (saved.moveProductive ready proper faces moved within) depth axis =
      samplePoint coordinates depth axis :=
  volume.movePoint_unmovePoint ready proper faces (samplePoint coordinates depth) (inside depth) depth axis

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.MotionModulus
