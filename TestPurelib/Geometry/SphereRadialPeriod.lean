module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.Period
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Radial comparison with original triangle and cap programme outputs

The ordinary-import client supplies the original retained map, preparation,
expression banks and boundary families to the radial comparison.
-/

namespace TestPurelib.Geometry.SphereRadialPeriod

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Geometric

/-- The finite radial moment and same supplied cap boundary pay their actual allowance. -/
example (index : Quadrant) (stage : Nat) :
    Norm.Basic.normSq (Radial.Period.sample stage -
      (Radial.Period.dissection (preparations.get index) (triangleMaps_get index) (capMaps_get index)
        (triangleExpressions.get index) (capExpressions.get index) (triangleFamilies.get index) capFamily).sample
        stage) ≤
      quarterRadius 8728 stage :=
  Radial.Period.sample_close (preparations.get index) (triangleMaps_get index) (capMaps_get index)
    (triangleExpressions.get index) (capExpressions.get index) (triangleFamilies.get index) capFamily stage

/-- Every positive tolerance has a paid comparison after independently supplied sample starts. -/
example (index : Quadrant) (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :=
  (Radial.Period.equivalent (preparations.get index) (triangleMaps_get index) (capMaps_get index)
    (triangleExpressions.get index) (capExpressions.get index) (triangleFamilies.get index) capFamily).compare
      leftStart rightStart target positive

/-- Independent original process states retain their own future-view comparison. -/
example (index : Quadrant)
    (leftState : (Radial.Period.radialName (preparations.get index) (triangleMaps_get index) (capMaps_get index)
      (triangleExpressions.get index) (capExpressions.get index)
      (triangleFamilies.get index) capFamily).name.process.State)
    (rightState : (Radial.Period.dissectionName (preparations.get index) (triangleMaps_get index) (capMaps_get index)
      (triangleExpressions.get index) (capExpressions.get index)
      (triangleFamilies.get index) capFamily).name.process.State) :=
  Radial.Period.basedEquivalent (preparations.get index) (triangleMaps_get index) (capMaps_get index)
    (triangleExpressions.get index) (capExpressions.get index) (triangleFamilies.get index) capFamily
    leftState rightState

private def leftName (index : Quadrant) :=
  Radial.Period.radialName (preparations.get index) (triangleMaps_get index) (capMaps_get index)
    (triangleExpressions.get index) (capExpressions.get index) (triangleFamilies.get index) capFamily

private def rightName (index : Quadrant) :=
  Radial.Period.dissectionName (preparations.get index) (triangleMaps_get index) (capMaps_get index)
    (triangleExpressions.get index) (capExpressions.get index) (triangleFamilies.get index) capFamily

/-- Two independent original histories pay a strict requested reading bound. -/
example (index : Quadrant) (leftState : (leftName index).name.process.State)
    (rightState : (rightName index).name.process.State) (target : Rational) (positive : 0 < target) :
    let smallPositive : 0 < target / 64 := Fraction.Order.Field.div_pos_direct positive
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))
    let tailPositive : 0 < target / 8 := Fraction.Order.Field.div_pos_direct positive (by decide)
    let left := Equivalence.Observation.Request.build ((leftName index).based leftState) (target / 64) smallPositive
    let right := Equivalence.Observation.Request.build ((rightName index).based rightState) (target / 64) smallPositive
    let compared := Equivalence.Observation.Comparison.build left.reading right.reading
      (Radial.Period.basedEquivalent (preparations.get index) (triangleMaps_get index) (capMaps_get index)
        (triangleExpressions.get index) (capExpressions.get index) (triangleFamilies.get index) capFamily
        leftState rightState) (target / 8) tailPositive
    Norm.Basic.normSq (compared.leftObservation.value - compared.rightObservation.value) < target := by
  have smallPositive : 0 < target / 64 := Fraction.Order.Field.div_pos_direct positive
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))
  have tailPositive : 0 < target / 8 := Fraction.Order.Field.div_pos_direct positive (by decide)
  let left := Equivalence.Observation.Request.build ((leftName index).based leftState) (target / 64) smallPositive
  let right := Equivalence.Observation.Request.build ((rightName index).based rightState) (target / 64) smallPositive
  let compared := Equivalence.Observation.Comparison.build left.reading right.reading
    (Radial.Period.basedEquivalent (preparations.get index) (triangleMaps_get index) (capMaps_get index)
      (triangleExpressions.get index) (capExpressions.get index) (triangleFamilies.get index) capFamily
      leftState rightState) (target / 8) tailPositive
  have paid := compared.requested_error_lt left right
  have budget : 16 * (target / 64 + target / 64) + 4 * (target / 8) = target := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    have scalar : (16 : Rational) * (64⁻¹ + 64⁻¹) + 4 * 8⁻¹ = 1 := by decide +kernel
    calc
      _ = (16 * (64⁻¹ + 64⁻¹) + 4 * 8⁻¹) * target := by ring1
      _ = _ := by rewrite [scalar]; ring1
  change Norm.Basic.normSq (compared.leftObservation.value - compared.rightObservation.value) < target
  rewrite [compared.leftObservation_eq, compared.rightObservation_eq]
  exact paid.trans_eq budget

end TestPurelib.Geometry.SphereRadialPeriod
