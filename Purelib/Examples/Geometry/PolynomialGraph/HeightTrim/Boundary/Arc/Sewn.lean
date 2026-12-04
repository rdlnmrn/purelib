module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Reading
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Geodesic
import Purelib.RationalFunctions.Curve.Differential.AffineClock
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Rat.Linear
import Purelib.Integration.Partition.Interval.Reading.Split
-- The final signed sum reduces the original retained arc reading.
import Purelib.Tactic.Ring

/-! # The original height arc read on the sewn disk's actual unit clock -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data
open Purelib.Data.List.Rat.Linear
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialMetric polynomialConnection)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)

/-- The original oriented boundary occurrence running from the actual cap to the rational top meet. -/
@[expose] public def sewnDiskArcCorner :=
  (saved.sewnDiskLayout proper).incidence.property.boundaryCorner (saved.sewnDiskArcSlot proper)

/-- A forward traversal of the arc scales its unit clock by the actual distance between its horizontal endpoints. -/
@[expose] public def sewnDiskArcSpeed : Rational :=
  saved.lower.interval.lower - 1 / 2

/-- Map the actual unit clock to the original negative horizontal coordinate. -/
@[expose] public def sewnDiskArcTime (time : Rational) : Rational :=
  -saved.lower.interval.lower + saved.sewnDiskArcSpeed * time

/-- The whole unit clock maps into the strictly negative domain of the original quotient. -/
public theorem sewnDiskArcTime_negative {time : Rational} (after : time ≤ 1) : saved.sewnDiskArcTime time < 0 := by
  have scale : 0 ≤ saved.sewnDiskArcSpeed := Arithmetic.sub_nonneg_direct saved.refines.1.1
  have fixed : -saved.lower.interval.lower ≤ -saved.lower.interval.lower := le_rfl
  have near := Arithmetic.add_le_add_direct fixed (Arithmetic.mul_le_mul_of_nonneg_left_direct after scale)
  have upper : saved.sewnDiskArcTime time ≤ -(1 / 2 : Rational) :=
    near.trans_eq (by unfold sewnDiskArcSpeed; ring1)
  exact upper.trans_lt (by decide +kernel)

/-- The exact original arc curve and the retained sewn jet have the same physical positions on their paired clocks. -/
private theorem sewnDiskArc_original
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskArcCorner proper))
    (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    jet.curve.point time = Arc.curve.point (saved.sewnDiskArcTime time) := by
  let layout := saved.sewnDiskLayout proper
  let pack (point : Point Rational) : Canonical := ⟨point.x, point.y⟩
  have atArc := Sewing.EdgeJet.point layout (saved.sewnDiskArcCorner proper) jet time before after
  change jet.curve.point time = pack (layout.boundaryCurve (saved.sewnDiskArcSlot proper) time) at atArc
  rw [saved.sewnDiskArc_eq proper time before after] at atArc
  have horizontal : -saved.sewnDiskArcTime time =
      (1 - time) * saved.lower.interval.lower + time * (1 / 2) := by
    unfold sewnDiskArcTime sewnDiskArcSpeed
    ring1
  have value := Arc.point (saved.sewnDiskArcTime_negative after)
  rw [horizontal] at value
  exact atArc.trans value.symm

/-- The same original formal velocity and acceleration scale by the actual affine arc speed. -/
public theorem sewnDiskArc_jets
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskArcCorner proper))
    (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    jet.first.tangent time = Arc.velocity.tangent (saved.sewnDiskArcTime time) * ⟨saved.sewnDiskArcSpeed, 0⟩ ∧
      jet.second.tangent time = (⟨saved.sewnDiskArcSpeed, 0⟩ : Canonical) *
        (Arc.acceleration.tangent (saved.sewnDiskArcTime time) * ⟨saved.sewnDiskArcSpeed, 0⟩) := by
  apply Differential.affineClock_jets Arc.velocity Arc.acceleration jet.first jet.second
    (-saved.lower.interval.lower) saved.sewnDiskArcSpeed _ time before after
  intro input lower upper
  exact ⟨Arc.defined (saved.sewnDiskArcTime_negative upper), jet.defined input lower upper,
    saved.sewnDiskArc_original proper jet input lower upper⟩

/-- The actual normalized sewn geodesic coefficient is the old original arc rate times its signed clock speed. -/
public theorem sewnDiskArc_coefficient
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskArcCorner proper))
    (grid : Quadrature) (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    jet.smoothCoefficient (polynomialConnection height) grid time / grid.fullTurnDenominator =
      saved.sewnDiskArcSpeed * Arc.coefficient grid (saved.sewnDiskArcTime time) := by
  let mapped := saved.sewnDiskArcTime time
  let speed := saved.sewnDiskArcSpeed
  let value := Arc.curve.point mapped
  let tangent := Arc.velocity.tangent mapped
  let second := Arc.acceleration.tangent mapped
  let position : Point Rational := ⟨value.re, value.im⟩
  let velocity : Point Rational := ⟨tangent.re, tangent.im⟩
  let acceleration : Point Rational := ⟨second.re, second.im⟩
  let factor : Canonical := ⟨speed, 0⟩
  have nonzero : speed ≠ 0 := (Arithmetic.sub_pos_direct proper).ne'
  have jets := saved.sewnDiskArc_jets proper jet time before after
  have original := saved.sewnDiskArc_original proper jet time before after
  rw [Arc.coefficient_eq_intrinsic grid (saved.sewnDiskArcTime_negative after)]
  unfold Sewing.EdgeJet.smoothCoefficient weightedTurningCoefficient
  rw [original, jets.1, jets.2]
  have first : (⟨(tangent * factor).re, (tangent * factor).im⟩ : Point Rational) =
      ⟨speed * velocity.x, speed * velocity.y⟩ := by
    apply Point.ext <;> dsimp only [factor, velocity, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  have last : (⟨(factor * (second * factor)).re, (factor * (second * factor)).im⟩ : Point Rational) =
      ⟨speed * speed * acceleration.x + 0 * velocity.x,
        speed * speed * acceleration.y + 0 * velocity.y⟩ := by
    apply Point.ext <;> dsimp only [factor, velocity, acceleration, Gaussian.Basic.mul_re,
      Gaussian.Basic.mul_im] <;> ring1
  let weight := grid.density ((polynomialMetric height).formAt position).determinant
  change weight * covariantTurningExpression (polynomialConnection height) position
      ⟨(tangent * factor).re, (tangent * factor).im⟩ ⟨(tangent * factor).re, (tangent * factor).im⟩
      ⟨(factor * (second * factor)).re, (factor * (second * factor)).im⟩ / grid.fullTurnDenominator =
    speed * (weight * covariantTurningExpression (polynomialConnection height) position velocity velocity
      acceleration / grid.fullTurnDenominator)
  rw [first, last, covariantTurningExpression_reparameterization _ _ _ _ speed 0 nonzero]
  simp only [-eq_self, -iff_self, Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The same clock depth gives identical original finite geodesic arc readings.

The two original tag words are related by the actual affine parameter
map. Its positive speed multiplies the unit-clock integrand and the
weight of each old arc interval by the same factor.
-/
public theorem sewnDiskArc_read
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (saved.sewnDiskArcCorner proper))
    (grid clock : Quadrature) :
    Clock.taggedReading clock.cells (jet.smoothCoefficient (polynomialConnection height) grid) /
      grid.fullTurnDenominator = saved.readArc grid clock.depth := by
  let read := fun time => Arc.coefficient grid (saved.sewnDiskArcTime time)
  let speed := saved.sewnDiskArcSpeed
  rw [← Clock.taggedReading_div]
  have same := Clock.taggedReading_congr clock.cells (first := fun time =>
    jet.smoothCoefficient (polynomialConnection height) grid time / grid.fullTurnDenominator)
    (last := fun time => speed * read time) (fun cell member => by
      have inside := (clock.contained member).1
      exact saved.sewnDiskArc_coefficient proper jet grid cell.start inside.1 inside.2)
  have scalar (cells : List Clock) :
      Clock.taggedReading cells (fun time => speed * read time) = speed * Clock.taggedReading cells read := by
    unfold Clock.taggedReading
    calc
      _ = (cells.map fun cell => (cell.signedLength * read cell.start) * speed).sum := by
        apply sum_congr
        intro cell _
        ring1
      _ = (cells.map fun cell => cell.signedLength * read cell.start).sum * speed :=
        sum_mul_right _ _ _
      _ = _ := by ring1
  have start : -saved.lower.interval.lower + speed * unit.lower = saved.arcSpan.lower := by
    dsimp only [unit, arcSpan]
    ring1
  have finish : -saved.lower.interval.lower + speed * unit.upper = saved.arcSpan.upper := by
    dsimp only [unit, arcSpan, speed, sewnDiskArcSpeed]
    ring1
  have rescale := Clock.taggedReading_dyadic_affine unit saved.arcSpan clock.depth (Arc.coefficient grid)
    (-saved.lower.interval.lower) speed start finish
  rw [same, scalar, clock.cells_eq]
  exact rescale.symm

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
