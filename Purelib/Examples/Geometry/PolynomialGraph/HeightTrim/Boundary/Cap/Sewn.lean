module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Payment
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Geodesic
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.List.Rat.Linear
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # The actual sewn cap reads its original zero smooth curvature -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data
open Purelib.Data.List.Rat.Linear
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialConnection)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)

/-- The original upward exterior occurrence of the same finite disk cap. -/
@[expose] public def sewnDiskCapCorner :=
  (saved.sewnDiskLayout proper).incidence.property.boundaryCorner (saved.sewnDiskCapSlot proper)

/-- The actual original quotient cap agrees with the original vertical affine segment. -/
private theorem sewnDiskCap_segment
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskCapCorner proper))
    (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    let x := saved.lower.interval.lower
    let h := (saved.truncationCap 1).y
    jet.curve.point time = (Line.segment ⟨x, 0⟩ ⟨x, h⟩).point time := by
  let layout := saved.sewnDiskLayout proper
  let pack (point : Point Rational) : Canonical := ⟨point.x, point.y⟩
  have original := Sewing.EdgeJet.point layout (saved.sewnDiskCapCorner proper) jet time before after
  change jet.curve.point time = pack (layout.boundaryCurve (saved.sewnDiskCapSlot proper) time) at original
  rw [saved.sewnDiskCap_eq proper time before after] at original
  dsimp only
  rw [original, Line.segment_point]
  apply Gaussian.Basic.ext <;> dsimp only [pack, truncationCap, truncationLift] <;> ring1

/-- The actual cap's retained first jet is the original cap velocity throughout the unit clock. -/
public theorem sewnDiskCap_velocity
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskCapCorner proper))
    (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    jet.first.tangent time = ⟨saved.capVelocity.x, saved.capVelocity.y⟩ := by
  let x := saved.lower.interval.lower
  let h := (saved.truncationCap 1).y
  let first : Canonical := ⟨x, 0⟩
  let last : Canonical := ⟨x, h⟩
  let segment := Line.segment first last
  let derivative := Differential.ofCurve segment
  have position (input : Rational) (lower : 0 ≤ input) (upper : input ≤ 1) :
      segment.denominatorAt input ≠ 0 ∧ jet.curve.denominatorAt input ≠ 0 ∧
        jet.curve.point input = segment.point input :=
    ⟨Line.segment_defined first last input, jet.defined input lower upper,
      saved.sewnDiskCap_segment proper jet input lower upper⟩
  have tangent := Differential.tangent_eq_of_interval derivative jet.first 0 1 (by decide +kernel)
    position time (Line.segment_defined first last time) (jet.defined time before after)
  rw [Line.segment_tangent first last derivative time] at tangent
  exact tangent.trans (by
    apply Gaussian.Basic.ext <;> dsimp only [last, first, capVelocity, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im] <;> ring1)

/-- The actual cap has zero acceleration in its original unit clock. -/
private theorem sewnDiskCap_acceleration
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskCapCorner proper))
    (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) : jet.second.tangent time = 0 := by
  let value : Canonical := ⟨saved.capVelocity.x, saved.capVelocity.y⟩
  let constant := Line.segment value value
  let derivative := Differential.ofCurve constant
  have position (input : Rational) (lower : 0 ≤ input) (upper : input ≤ 1) :
      constant.denominatorAt input ≠ 0 ∧ jet.first.tangentCurve.denominatorAt input ≠ 0 ∧
        jet.first.tangentCurve.point input = constant.point input := by
    refine ⟨Line.segment_defined value value input,
      jet.first.tangentCurve_defined input (jet.defined input lower upper), ?_⟩
    rw [jet.first.tangentCurve_point, saved.sewnDiskCap_velocity proper jet input lower upper, Line.segment_point]
    apply Gaussian.Basic.ext <;> dsimp only [value] <;> ring1
  have tangent := Differential.tangent_eq_of_interval derivative jet.second 0 1 (by decide +kernel) position
    time (Line.segment_defined value value time) (jet.first.tangentCurve_defined time (jet.defined time before after))
  rw [Line.segment_tangent value value derivative time] at tangent
  exact tangent.trans (by ring1)

/-- Every actual cap tag reads zero intrinsic geodesic curvature with the original induced metric. -/
public theorem sewnDiskCap_coefficient_zero
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskCapCorner proper))
    (grid : Quadrature) (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    jet.smoothCoefficient (polynomialConnection height) grid time = 0 := by
  let layout := saved.sewnDiskLayout proper
  let pack (point : Point Rational) : Canonical := ⟨point.x, point.y⟩
  have original := Sewing.EdgeJet.point layout (saved.sewnDiskCapCorner proper) jet time before after
  change jet.curve.point time = pack (layout.boundaryCurve (saved.sewnDiskCapSlot proper) time) at original
  rw [saved.sewnDiskCap_eq proper time before after] at original
  unfold Sewing.EdgeJet.smoothCoefficient weightedTurningCoefficient
  rw [original, saved.sewnDiskCap_velocity proper jet time before after,
    saved.sewnDiskCap_acceleration proper jet time before after]
  change _ * covariantTurningExpression (polynomialConnection height) (saved.truncationCap time)
    saved.capVelocity saved.capVelocity ⟨0, 0⟩ = 0
  rw [saved.truncationCap_geodesic_zero]
  ring1

/-- The entirely retained native cap clock adds zero to the signed smooth boundary sum. -/
public theorem sewnDiskCap_read_zero
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskCapCorner proper))
    (grid clock : Quadrature) :
    Clock.taggedReading clock.cells (jet.smoothCoefficient (polynomialConnection height) grid) = 0 := by
  have same := Clock.taggedReading_congr clock.cells (first := jet.smoothCoefficient (polynomialConnection height) grid)
    (last := fun _ => 0) (fun cell member => by
      have inside := (clock.contained member).1
      exact saved.sewnDiskCap_coefficient_zero proper jet grid cell.start inside.1 inside.2)
  rw [same]
  unfold Clock.taggedReading
  calc
    _ = (clock.cells.map fun _ => (0 : Rational)).sum := by
      apply sum_congr
      intro cell _
      exact Rat.Fraction.Field.mul_zero_direct cell.signedLength
    _ = _ := sum_zero clock.cells

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
