module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.CapComparison
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection.Boundary
public import Purelib.Approximation.Gaussian.Geometric.Comparison
public import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Radial moments and supplied dissection programmes

The finite radial rectangle moment is compared with the actual geometric sum
of supplied triangle and cap families, using the cap's retained boundary.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.Period

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric

variable {boundaries : Boundaries} {index : Quadrant} {map capMap : RationalMap}
variable (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
variable (triangle_eq : map = Triangle.Radial.Map.ofQuadrant index)
variable (cap_eq : capMap = Cap.Map.ofPrepared prepared)
variable (triangleExpressions : RationalMap.Expressions map) (capExpressions : RationalMap.Expressions capMap)
variable (triangle : Triangle.Integral.ModelFamily triangleExpressions) (cap : Cap.Integral.ModelFamily)

/-- The supplied original geometric programmes, added at their original common stage. -/
@[expose] def dissection : GeometricApproximation :=
  (Triangle.Integral.programOfFamily triangle_eq triangleExpressions triangle).geometric.add
    (Cap.Integral.programOfFamily prepared cap_eq capExpressions cap).geometric

/-- The actual radial rectangle integral at the doubled polynomial depth. -/
@[expose] def sample (stage : Nat) : Canonical :=
  ⟨Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * stage)), 0⟩

/-- The actual radial sample and supplied dissection sample have the finite cap-boundary allowance. -/
theorem sample_close (stage : Nat) :
    Norm.Basic.normSq (sample stage - (dissection prepared triangle_eq cap_eq triangleExpressions
      capExpressions triangle cap).sample stage) ≤ quarterRadius 8728 stage := by
  have sewn := Dissection.Boundary.moment_eq_outer triangle_eq triangleExpressions stage
    (triangle stage) (cap stage)
  have outer := Dissection.Boundary.programOfFamily_geometric_sample_eq_outer prepared triangle_eq cap_eq
    triangleExpressions capExpressions triangle cap stage
  have bound := CapComparison.moment_right boundaries prepared stage (cap stage)
  change Norm.Basic.normSq (sample stage -
    ((Triangle.Integral.programOfFamily triangle_eq triangleExpressions triangle).geometric.add
      (Cap.Integral.programOfFamily prepared cap_eq capExpressions cap).geometric).sample stage) ≤ _
  rewrite [outer, ← sewn]
  rewrite [← sewn] at bound
  change (_ - (_ + _)) ^ 2 + (0 - (0 + 0)) ^ 2 ≤ _
  change (_ - (_ + _)) ^ 2 ≤ _ at bound
  have same : (0 : Rational) - (0 + 0) = 0 := by ring1
  rewrite [same]
  have zero : (0 : Rational) ^ 2 = 0 := by decide
  rewrite [zero]
  have zeroAdd (value : Rational) : value + 0 = value := by ring1
  rewrite [zeroAdd]
  exact bound

private theorem allowance_nonnegative : (0 : Rational) ≤ (8728 : Nat) :=
  Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 8728) (Nat.zero_le _)

/-- Turn a decaying comparison with one geometric source into a geometric radial stream. -/
private def radialOfSource (source : GeometricApproximation)
    (close : ∀ stage, Norm.Basic.normSq (sample stage - source.sample stage) ≤ quarterRadius 8728 stage) :
    GeometricApproximation where
  sample := sample
  errorScale := 2 * (8728 + 2 * (source.errorScale + 8728))
  errorScale_nonneg := by
    have inner : 0 ≤ source.errorScale + (8728 : Rational) :=
      (show (0 : Rational) = 0 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct source.errorScale_nonneg allowance_nonnegative)
    have doubled : 0 ≤ (2 : Rational) * (source.errorScale + 8728) :=
      Arithmetic.mul_nonneg_direct (by decide) inner
    have total : 0 ≤ (8728 : Rational) + 2 * (source.errorScale + 8728) :=
      (show (0 : Rational) = 0 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct allowance_nonnegative doubled)
    exact Arithmetic.mul_nonneg_direct (by decide) total
  later_close := by
    intro earlier later order
    have last := (close later).trans (quarterRadius_antitone allowance_nonnegative order)
    have middle := source.later_close order
    have first := close earlier
    rewrite [Norm.Bounds.normSq_sub_symm] at first
    have bound := Norm.Bounds.normSq_sub_le_weighted_sum (sample later) (source.sample later)
      (source.sample earlier) (sample earlier) _ _ _ last middle first
    exact bound.trans_eq (quarterRadius_weighted_sum 8728 source.errorScale 8728 earlier)
  centerBound := 2 * (source.centerBound + 8728)
  centerBound_nonneg := by
    have total : 0 ≤ source.centerBound + (8728 : Rational) :=
      (show (0 : Rational) = 0 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct source.centerBound_nonneg allowance_nonnegative)
    exact Arithmetic.mul_nonneg_direct (by decide) total
  sample_bounded := by
    intro stage
    have bounded := (close stage).trans (quarterRadius_le_scale allowance_nonnegative stage)
    exact (Norm.Bounds.value_normSq_le_of_offset bounded).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (source.sample_bounded stage)
          (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 8728))
        (by decide))

/-- The actual radial moments form a geometric stream paid by the supplied dissection's tail. -/
def radial : GeometricApproximation :=
  radialOfSource (dissection prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap)
    (sample_close prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap)

/-- The radial stream reads its actual finite rectangle moment at every stage. -/
theorem radial_sample (stage : Nat) :
    (radial prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap).sample stage = sample stage :=
  (rfl)

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The named radial stream retains the actual finite rectangle moments. -/
@[expose] def radialName : CoherentNamed :=
  CoherentNamed.ofApproximation
    (radial prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap).toApproximation

/-- The named sum retains both original supplied dissection programme outputs. -/
@[expose] def dissectionName : CoherentNamed :=
  CoherentNamed.add (Triangle.Integral.programOfFamily triangle_eq triangleExpressions triangle).output
    (Cap.Integral.programOfFamily prepared cap_eq capExpressions cap).output

/-- The radial and original dissection outputs agree through their paid finite tails.

The geometric sum supplies its own movement bounds; the nonzero same-stage
bridge is paid by the actual supplied cap boundary at each stage.
-/
def equivalent : Equivalence.NamedEquivalent
    (radialName prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap).name
    (dissectionName prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap).name := by
  let source := dissection prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap
  let radialStream := radial prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap
  have distance : ∀ stage, Norm.Basic.normSq (radialStream.sample stage - source.sample stage) ≤
      quarterRadius 8728 stage := by
    intro stage
    rewrite [radial_sample]
    exact sample_close prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap stage
  have compared := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (radialStream.equivalentOfSamplesClose source 8728 allowance_nonnegative distance)
  have original := Dissection.Boundary.programOfFamily_output_equivalent prepared triangle_eq cap_eq
    triangleExpressions capExpressions triangle cap
    (Triangle.Integral.programOfFamily triangle_eq triangleExpressions triangle)
    (Cap.Integral.programOfFamily prepared cap_eq capExpressions cap) rfl rfl source
    (Dissection.Boundary.programOfFamily_geometric_sample_eq_outer prepared triangle_eq cap_eq
      triangleExpressions capExpressions triangle cap)
  exact compared.trans original.symm

/-- Compare the two supplied original readings, preserving both states and the paid tail. -/
def observation
    (left : Equivalence.Observation.Reading
      (radialName prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap))
    (right : Equivalence.Observation.Reading
      (dissectionName prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap))
    (target : Rational) (positive : 0 < target) : Equivalence.Observation.Comparison left right target :=
  Equivalence.Observation.Comparison.build left right
    (equivalent prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap) target positive

/-- Compare the future views based at independently supplied original process states. -/
def basedEquivalent
    (leftState : (radialName prepared triangle_eq cap_eq triangleExpressions
      capExpressions triangle cap).name.process.State)
    (rightState : (dissectionName prepared triangle_eq cap_eq triangleExpressions
      capExpressions triangle cap).name.process.State) :
    Equivalence.NamedEquivalent
      ((radialName prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap).based leftState).name
      ((dissectionName prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap).based
        rightState).name :=
  ((radialName prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap).basedEquivalent
    leftState).symm.trans
    ((equivalent prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap).trans
      ((dissectionName prepared triangle_eq cap_eq triangleExpressions capExpressions triangle cap).basedEquivalent
        rightState))

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.Period

end
