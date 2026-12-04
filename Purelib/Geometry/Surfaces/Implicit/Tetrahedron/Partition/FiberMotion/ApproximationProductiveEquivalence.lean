module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Approximation.Productive
-- Compare the exact finite samples and reuse the owner's joint spatial and depth bound.
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Cartesian
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Operational equivalence for the original productive ambient motions -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.MotionModulus

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.Depth (rateDepth rateDepth_tail)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition}

/-- Retain the actual forward or inverse productive string of finite observations. -/
private def output (saved : volume.MotionModulus) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) (axis : Fin 3) : GeometricApproximation :=
  if backward then saved.unmoveProductive ready proper faces coordinates inside axis
  else saved.moveProductive ready proper faces coordinates inside axis

/-- Both selected productive outputs read the same chosen original finite motion. -/
private theorem output_sample (saved : volume.MotionModulus) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (coordinates : Fin 3 → GeometricApproximation)
    (inside : ∀ depth, box.Contains (samplePoint coordinates depth)) (axis : Fin 3) (depth : Nat) :
    (output saved backward ready proper faces coordinates inside axis).sample depth =
      realPoint ((directedPoint backward ready proper
        (samplePoint coordinates depth) (inside depth) depth).val axis) := by
  cases backward
  · exact saved.moveProductive_sample ready proper faces coordinates inside depth axis
  · exact saved.unmoveProductive_sample ready proper faces coordinates inside depth axis

/-- Qualitatively equivalent original inputs pay explicit later floors for the two actual output streams. -/
private def equivalentOutput (saved : volume.MotionModulus) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (first last : Fin 3 → GeometricApproximation)
    (start : ∀ depth, box.Contains (samplePoint first depth))
    (finish : ∀ depth, box.Contains (samplePoint last depth))
    (same : ∀ axis, Equivalent (first axis).toApproximation (last axis).toApproximation) (axis : Fin 3) :
    Equivalent (output saved backward ready proper faces first start axis).toApproximation
      (output saved backward ready proper faces last finish axis).toApproximation where
  compare leftStart rightStart target positive := by
    let radius := min (1 : Rational) target
    have radiusPositive : 0 < radius := Basic.lt_min (by decide +kernel) positive
    let half := radius / 2
    have halfPositive : 0 < half := Field.div_pos_direct radiusPositive (by decide +kernel)
    let spatialRate := volume.motionSpatialRate ready axis
    have spatialNonnegative : 0 ≤ spatialRate := volume.motionSpatialRate_nonneg ready axis
    let gap := min 1 (half / (spatialRate + 1))
    have gapPositive : 0 < gap := Basic.lt_min (by decide +kernel)
      (Field.div_pos_direct halfPositive
        (Arithmetic.add_pos_of_nonneg_of_pos_direct spatialNonnegative (by decide +kernel)))
    have paidSpatial : spatialRate * gap < half := Field.mul_min_one_div_lt spatialNonnegative halfPositive
    let depthRate := volume.motionDepthRate ready axis + saved.spatialRate axis
    have depthNonnegative : 0 ≤ depthRate :=
      Arithmetic.add_le_add_direct (volume.motionDepthRate_nonneg ready axis) (saved.spatialRate_nonneg axis)
    let depth := rateDepth (1 / 2) depthRate half
    let paidDepth {stage : Nat} (enough : depth ≤ stage) :
        (1 / 2 : Rational) ^ stage * depthRate ≤ half :=
      rateDepth_tail (by decide +kernel) (by decide +kernel) depthNonnegative halfPositive stage enough
    let matched := GeometricApproximation.compareCartesianTails first last same gap gapPositive
      (max leftStart depth) (max rightStart depth)
    have leftStart_le := (Purelib.Data.Nat.Order.le_max_left leftStart depth).trans matched.property.1
    have rightStart_le := (Purelib.Data.Nat.Order.le_max_left rightStart depth).trans matched.property.2.1
    refine ⟨matched.val.1, matched.val.2, leftStart_le, rightStart_le, ?_⟩
    intro earlier later leftOrder rightOrder
    let left := samplePoint first earlier
    let right := samplePoint last later
    let before := (directedPoint backward ready proper left (start earlier) earlier).val axis
    let after := (directedPoint backward ready proper right (finish later) later).val axis
    have close (selected : Fin 3) : Fraction.abs (right selected - left selected) ≤ gap :=
      (matched.property.2.2 leftOrder rightOrder selected).le
    have paid : Fraction.abs (before - after) < radius := by
      have forwardDepth : depth ≤ earlier := (Purelib.Data.Nat.Order.le_max_right leftStart depth).trans
        (matched.property.1.trans leftOrder)
      have inverseDepth : depth ≤ later := (Purelib.Data.Nat.Order.le_max_right rightStart depth).trans
        (matched.property.2.1.trans rightOrder)
      have total {stage : Nat} (enough : depth ≤ stage) :
          spatialRate * gap + (1 / 2 : Rational) ^ stage * depthRate < radius :=
        (Arithmetic.add_lt_add_right_direct paidSpatial _).trans_le
          ((Arithmetic.add_le_add_direct (Basic.le_refl _) (paidDepth enough)).trans_eq
            (Fraction.Field.two_halves radius))
      by_cases ordered : earlier ≤ later
      · exact (directedPoint_gap saved backward ready proper faces (start earlier) (finish later)
          ordered axis gap gapPositive.le close).trans_lt (total forwardDepth)
      · have reversed (selected : Fin 3) : Fraction.abs (left selected - right selected) ≤ gap :=
          (Bounds.Abs.abs_sub_comm_direct _ _).trans_le (close selected)
        have other := directedPoint_gap saved backward ready proper faces (finish later) (start earlier)
          (Nat.le_of_lt (Nat.lt_of_not_ge ordered)) axis gap gapPositive.le reversed
        exact ((Bounds.Abs.abs_sub_comm_direct _ _).trans_le other).trans_lt (total inverseDepth)
    rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
      output_sample, output_sample, realPoint_sub, normSq_realPoint, ← Bounds.Abs.abs_sq_direct]
    have squared : Fraction.abs (before - after) ^ 2 < radius ^ 2 := by
      rw [pow_two, pow_two]
      exact (Arithmetic.mul_le_mul_of_nonneg_right_direct paid.le (Arithmetic.abs_nonneg_direct _)).trans_lt
        (Arithmetic.mul_lt_mul_of_pos_left_direct radiusPositive paid)
    have limit : radius ^ 2 ≤ target := by
      rw [pow_two]
      exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_left 1 target) radiusPositive.le).trans
        ((Fraction.Field.one_mul _).trans_le (Basic.min_le_right 1 target))
    exact squared.trans_le limit

/-- Operationally equivalent input presentations yield the same productive forward point. -/
public def moveProductive_equivalent (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (first last : Fin 3 → GeometricApproximation)
    (start : ∀ depth, box.Contains (samplePoint first depth))
    (finish : ∀ depth, box.Contains (samplePoint last depth))
    (same : ∀ axis, Equivalent (first axis).toApproximation (last axis).toApproximation) (axis : Fin 3) :
    Equivalent (saved.moveProductive ready proper faces first start axis).toApproximation
      (saved.moveProductive ready proper faces last finish axis).toApproximation :=
  equivalentOutput saved false ready proper faces first last start finish same axis

/-- Operationally equivalent input presentations yield the same productive inverse point. -/
public def unmoveProductive_equivalent (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (first last : Fin 3 → GeometricApproximation)
    (start : ∀ depth, box.Contains (samplePoint first depth))
    (finish : ∀ depth, box.Contains (samplePoint last depth))
    (same : ∀ axis, Equivalent (first axis).toApproximation (last axis).toApproximation) (axis : Fin 3) :
    Equivalent (saved.unmoveProductive ready proper faces first start axis).toApproximation
      (saved.unmoveProductive ready proper faces last finish axis).toApproximation :=
  equivalentOutput saved true ready proper faces first last start finish same axis

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.MotionModulus
