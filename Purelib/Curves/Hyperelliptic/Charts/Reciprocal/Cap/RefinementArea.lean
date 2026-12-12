module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Reciprocal.Bounds
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRadialGeometry
import Purelib.Integration.Path.Dyadic.DyadicBoundaryRibbon
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments
import Purelib.Integration.Path.Dyadic.DyadicAreaRefinement
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBoundary
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Affine.ReciprocalRadial

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction.Order

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib.Polynomial

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-!
# Refinement error for the retained reciprocal cap polynomial

The existing energy cache supplies the polynomial and its finite coefficient
and Taylor bounds. These control every actual inverse source arc, and hence
the area difference between any coarse depth and any further finite depth.
-/

open Purelib.Geometry.Rational.Affine

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RefinementArea

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Data.Gaussian.Basic.Canonical

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {collar :
  ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar} {differential :
    Differentials.Basic.Differential genus} {index : Nat} {box : Rational.Box}
  {sample : Primitives.Sample cap differential index box}

/-- The squared-increment ceiling computed from the retained polynomial derivative and Taylor bounds on the reciprocal
disk. -/
def lipschitz (bounds : EnergyBounds sample) : Fraction.Rational := 2 *
  (bounds.coefficient + 4 * bounds.remainder)

/-- The retained polynomial squared-increment ceiling is nonnegative. -/
theorem lipschitz_nonnegative (bounds : EnergyBounds sample) : 0 ≤
  lipschitz bounds :=
  Arithmetic.mul_nonneg_direct (by decide)
    (add_nonneg bounds.coefficient_nonnegative
      (Arithmetic.mul_nonneg_direct (by decide) bounds.remainder_nonnegative))

/-- Two points in the original reciprocal disk satisfy the polynomial squared-increment bound from the retained energy
cache. -/
theorem polynomial_increment_le (bounds : EnergyBounds sample) {first
  last : Gaussian.Basic.Canonical}
    (firstInside : Dense.Gaussian.Reciprocal.Bounds.InDisk curve.polynomial first)
    (lastInside : Dense.Gaussian.Reciprocal.Bounds.InDisk curve.polynomial last) :
    Gaussian.Norm.Basic.normSq (sample.primitive.value.eval last - sample.primitive.value.eval first) ≤
      lipschitz bounds * Gaussian.Norm.Basic.normSq (last -
      first) := by
  have distance : Gaussian.Norm.Basic.normSq (last - first) ≤ 4 :=
    (Gaussian.Norm.Bounds.normSq_sub_le_two last first).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (add_le_add (Dense.Gaussian.Reciprocal.Bounds.disk_unit_bound lastInside)
        (Dense.Gaussian.Reciprocal.Bounds.disk_unit_bound firstInside))
      (by decide)).trans_eq (by decide : (2 : Fraction.Rational) * (1 + 1) = 4))
  have squared : Gaussian.Norm.Basic.normSq (last - first) ^ 2 ≤ 4 * Gaussian.Norm.Basic.normSq (last
    - first) := by
    simpa only [pow_two] using Arithmetic.mul_le_mul_of_nonneg_right_direct distance
      (Gaussian.Norm.Basic.normSq_nonneg (last - first))
  have remainder := (bounds.increment_le firstInside lastInside).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct squared bounds.remainder_nonnegative)
  have affine : Gaussian.Norm.Basic.normSq (sample.coefficient.eval first * (last - first)) ≤
    bounds.coefficient * Gaussian.Norm.Basic.normSq (last - first) := by
    rw [Gaussian.Norm.Basic.normSq_mul]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (bounds.coefficient_le firstInside)
      (Gaussian.Norm.Basic.normSq_nonneg _)
  have identity : sample.primitive.value.eval last - sample.primitive.value.eval first =
      (sample.primitive.value.eval last - sample.primitive.value.eval first - sample.coefficient.eval first * (last -
        first)) +
        sample.coefficient.eval first * (last - first) := by ring1
  rw [identity]
  exact (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (add_le_add remainder affine) (by decide)).trans_eq (by
        unfold lipschitz;
        ring1))

/-- The retained inverse-arc slope ceiling, including the original reciprocal distance factor eight. -/
def arcSlope (bounds : EnergyBounds sample) : Fraction.Rational := 8 *
  lipschitz bounds

/-- The retained inverse-arc slope ceiling is nonnegative. -/
theorem arcSlope_nonnegative (bounds : EnergyBounds sample) : 0 ≤
  arcSlope bounds :=
  Arithmetic.mul_nonneg_direct (by decide)
    (lipschitz_nonnegative bounds)

/-- The finite dyadic area-refinement scale computed from the original inverse-arc slope. -/
def areaScale (bounds : EnergyBounds sample) : Fraction.Rational := 4 *
  arcSlope bounds ^ 2

/-- The retained area-refinement scale is nonnegative. -/
theorem areaScale_nonnegative (bounds : EnergyBounds sample) : 0 ≤
  areaScale bounds :=
  Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)

/-- The actual inverse source arc satisfies the retained slope bound between two unit-interval parameters on one
original ambient side. -/
theorem inverse_arc_increment_le (bounds : EnergyBounds sample) {first
  last : Gaussian.Basic.Canonical}
    (firstInside : (Branches.Cuts.Ambient curve).Contains first) (lastInside :
      (Branches.Cuts.Ambient curve).Contains last)
    (side : PreparedBoundarySegments.SameSide (Branches.Cuts.Ambient curve) first last)
    {left right : Fraction.Rational} (leftUnit : 0 ≤ left ∧ left ≤ 1) (rightUnit : 0 ≤ right ∧ right ≤ 1) :
    Gaussian.Norm.Basic.normSq (sample.primitive.value.eval
      ((ReciprocalRadial.source first last right)⁻¹) -
      sample.primitive.value.eval ((ReciprocalRadial.source first last left)⁻¹))
        ≤ arcSlope bounds * (right - left) ^ 2 := by
  have leftDisk := ReciprocalExteriorCollar.inverse_inDisk curve
    (ReciprocalRadialGeometry.source_boundary firstInside lastInside side leftUnit)
  have rightDisk := ReciprocalExteriorCollar.inverse_inDisk curve
    (ReciprocalRadialGeometry.source_boundary firstInside lastInside side rightUnit)
  exact (polynomial_increment_le bounds leftDisk rightDisk).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (ReciprocalRadialGeometry.inverse_distance firstInside lastInside side rightUnit
        leftUnit)
      (lipschitz_nonnegative bounds)).trans_eq (by
          unfold arcSlope;
          ring1))

/-- Any further finite inverse-arc refinement differs from the coarse dyadic area by at most the retained
quarter-geometric bound. -/
theorem arc_refinement_bound (bounds : EnergyBounds sample) {first last
  : Gaussian.Basic.Canonical}
    (firstInside : (Branches.Cuts.Ambient curve).Contains first) (lastInside :
      (Branches.Cuts.Ambient curve).Contains last)
    (side : PreparedBoundarySegments.SameSide (Branches.Cuts.Ambient curve) first last) (coarse fine
      : Nat) :
    Gaussian.Norm.Basic.normSq (ReciprocalRadialGeometry.arcArea
      sample.primitive.value.eval (coarse + fine) first last -
      ReciprocalRadialGeometry.arcArea sample.primitive.value.eval coarse first last) ≤
        quarterRadius (areaScale bounds)
        coarse := by
  have estimate := Path.Dyadic.DyadicAreaRefinement.dyadicArea_refinement_bound
    (fun parameter => sample.primitive.value.eval ((ReciprocalRadial.source
      first last parameter)⁻¹))
    (arcSlope_nonnegative bounds) (fun _ _ leftUnit rightUnit =>
      inverse_arc_increment_le bounds firstInside lastInside side
      leftUnit rightUnit)
    coarse fine (first := 0) (last := 1) (by decide) (by decide) (by decide)
  exact estimate.trans_eq (by unfold areaScale; rw [show ((1 :
    Fraction.Rational) - 0) ^ 4 = 1 by decide]; ring1)

/-- The affine source segment between an original centered parent's endpoints is exactly its retained point map. -/
private theorem parent_source (parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential)
  (parameter : Fraction.Rational) :
    ReciprocalRadial.source (parent.edge.point 0) (parent.edge.point 1)
      parameter = parent.edge.point parameter := by
  change parent.edge.localSegment.pointAt 0 + Gaussian.Scale.scale parameter
    (parent.edge.localSegment.pointAt 1 - parent.edge.localSegment.pointAt 0) = parent.edge.localSegment.pointAt
      parameter
  rw [Geometry.ClearPath.ClearSegment.pointAt_zero, Geometry.ClearPath.ClearSegment.pointAt_one]
  rfl

/-- An original parent on the ambient boundary satisfies the same retained inverse-arc increment ceiling. -/
theorem parent_increment_le (bounds : EnergyBounds sample) {parent :
  Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
    (boundary : PreparedBoundarySegments.ParentOnBoundary parent (Branches.Cuts.Ambient curve))
    {left right : Fraction.Rational} (leftUnit : 0 ≤ left ∧ left ≤ 1) (rightUnit : 0 ≤ right ∧ right ≤ 1) :
    Gaussian.Norm.Basic.normSq (sample.primitive.value.eval ((parent.edge.point right)⁻¹) -
      sample.primitive.value.eval ((parent.edge.point left)⁻¹)) ≤
      arcSlope bounds * (right - left) ^ 2 := by
  have estimate := inverse_arc_increment_le bounds
    boundary.startInside boundary.finishInside boundary.side leftUnit rightUnit
  rw [parent_source,
    parent_source] at estimate
  exact estimate

/-- The same estimate applies to the anchored path used by the retained
regular parent comparison. Its primitive origin cancels exactly. -/
theorem parent_refinement_bound (bounds : EnergyBounds sample) {parent
  : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
    (boundary : PreparedBoundarySegments.ParentOnBoundary parent (Branches.Cuts.Ambient curve))
      (coarse fine : Nat) :
    Gaussian.Norm.Basic.normSq (Path.Dyadic.DyadicBoundaryRibbon.dyadicArea
        (fun parameter => sample.primitive.value.eval ((parent.edge.point parameter)⁻¹) - sample.primitive.value.eval
          ((parent.edge.point 0)⁻¹))
        (coarse + fine) 0 1 -
      Path.Dyadic.DyadicBoundaryRibbon.dyadicArea
        (fun parameter => sample.primitive.value.eval ((parent.edge.point parameter)⁻¹) - sample.primitive.value.eval
          ((parent.edge.point 0)⁻¹))
        coarse 0 1) ≤ quarterRadius
          (areaScale bounds) coarse := by
  have bounded (left right : Fraction.Rational) (leftUnit : 0 ≤ left ∧ left ≤ 1) (rightUnit : 0 ≤ right ∧ right ≤ 1) :
      Gaussian.Norm.Basic.normSq ((sample.primitive.value.eval ((parent.edge.point right)⁻¹) -
        sample.primitive.value.eval ((parent.edge.point 0)⁻¹)) -
        (sample.primitive.value.eval ((parent.edge.point left)⁻¹) - sample.primitive.value.eval ((parent.edge.point
          0)⁻¹))) ≤
          arcSlope bounds * (right - left) ^ 2 := by
    rw [show (sample.primitive.value.eval ((parent.edge.point right)⁻¹) - sample.primitive.value.eval
      ((parent.edge.point 0)⁻¹)) -
        (sample.primitive.value.eval ((parent.edge.point left)⁻¹) - sample.primitive.value.eval ((parent.edge.point
          0)⁻¹)) =
        sample.primitive.value.eval ((parent.edge.point right)⁻¹) - sample.primitive.value.eval ((parent.edge.point
          left)⁻¹) by ring1]
    exact parent_increment_le bounds boundary leftUnit rightUnit
  have estimate := Path.Dyadic.DyadicAreaRefinement.dyadicArea_refinement_bound _
    (arcSlope_nonnegative bounds) bounded
    coarse fine (first := 0) (last := 1) (by decide) (by decide) (by decide)
  exact estimate.trans_eq (by unfold areaScale; rw [show ((1 :
    Fraction.Rational) - 0) ^ 4 = 1 by decide]; ring1)

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RefinementArea
