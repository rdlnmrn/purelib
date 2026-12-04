module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Enclosure
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Geodesic
-- The straight occurrences use the same checked source boundary label table.
-- The paired clock identity reduces the original horizontal finite sum.
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Topology.Polygon.Stokes
import Purelib.Integration.Partition.Interval.Reading.Split
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # The physical straight sides of the sewn height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data
open Purelib.Data.List.Rat.Linear
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialConnection)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)

/-- The four straight exterior sides inherited from the original square. -/
public inductive StraightSide where
  | bottomLeft
  | top
  | left
  | bottomRight

namespace StraightSide

/-- The position of the original straight occurrence in the actual exterior edge word. -/
@[expose] public def index : StraightSide → Nat
  | .bottomLeft => 0
  | .top => 1
  | .left => 2
  | .bottomRight => 3

/-- The straight side's ordered nominal endpoints in the exact sewn layout. -/
private def edge : StraightSide → OrientedEdge 6
  | .bottomLeft => ⟨0, 1⟩
  | .top => ⟨4, 3⟩
  | .left => ⟨3, 0⟩
  | .bottomRight => ⟨1, 2⟩

/-- Select the checked exterior occurrence itself. -/
@[expose] public def slot (side : StraightSide) : Fin (saved.sewnDiskLayout proper).triangulation.boundary.length :=
  ⟨side.index, (saved.sewnDiskBoundary_size proper).symm ▸ (show side.index < 6 by cases side <;> decide +kernel)⟩

/-- Start of this directed occurrence on the original truncated square. -/
@[expose] public def start : StraightSide → Point Rational
  | .bottomLeft => ⟨0, 0⟩
  | .top => ⟨1 / 2, 1⟩
  | .left => ⟨0, 1⟩
  | .bottomRight => ⟨1 / 2, 0⟩

/-- Finish of this directed occurrence on the original truncated square. -/
@[expose] public def finish : StraightSide → Point Rational
  | .bottomLeft => ⟨1 / 2, 0⟩
  | .top => ⟨0, 1⟩
  | .left => ⟨0, 0⟩
  | .bottomRight => ⟨saved.lower.interval.lower, 0⟩

/-- The actual straight boundary occurrence starts at its original outgoing corner. -/
@[expose] public def corner (side : StraightSide) :=
  (saved.sewnDiskLayout proper).incidence.property.boundaryCorner (side.slot saved proper)

/-- The actual straight edge traverses the original physical segment in its retained orientation. -/
public theorem point_eq (side : StraightSide) (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    (saved.sewnDiskLayout proper).boundaryCurve (side.slot saved proper) time =
      affineCombination (1 - time) side.start time (side.finish saved) := by
  have edge := saved.sewnDiskBoundary_edge proper side.index (side.slot saved proper) rfl side.edge
    (by cases side <;> intro bound <;> rfl)
  rw [saved.sewnDiskBoundary_eq proper _ time before after]
  dsimp only
  rw [edge]
  cases side
  · change truncationLift (affineCombination (1 - time) ⟨0, 0⟩ time ⟨1 / 2, 0⟩) = _
    have shape : affineCombination (1 - time) ⟨0, 0⟩ time ⟨1 / 2, 0⟩ = ⟨time * (1 / 2), 0⟩ := by
      apply Point.ext <;> dsimp only [affineCombination] <;> ring1
    rw [shape, truncationLift_bottom]
    exact shape.symm
  · change truncationLift (affineCombination (1 - time) ⟨1 / 2, 1⟩ time ⟨0, 1⟩) = _
    have shape : affineCombination (1 - time) ⟨1 / 2, 1⟩ time ⟨0, 1⟩ = ⟨(1 - time) * (1 / 2), 1⟩ := by
      apply Point.ext <;> dsimp only [affineCombination] <;> ring1
    have first : (1 : Rational) - time ≤ 1 :=
      (Arithmetic.sub_le_sub_direct le_rfl before).trans_eq (by decide +kernel)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct first (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    have inside : (1 - time) * (1 / 2) ≤ (1 / 2 : Rational) := scaled.trans_eq (by decide +kernel)
    rw [shape, truncationLift_top inside]
    exact shape.symm
  · change truncationLift (affineCombination (1 - time) ⟨0, 1⟩ time ⟨0, 0⟩) = _
    have shape : affineCombination (1 - time) ⟨0, 1⟩ time ⟨0, 0⟩ = ⟨0, 1 - time⟩ := by
      apply Point.ext <;> dsimp only [affineCombination] <;> ring1
    rw [shape]
    change truncationLift ⟨0, 1 - time⟩ = _
    have equal : truncationLift ⟨0, 1 - time⟩ = ⟨0, 1 - time⟩ := by
      simp only [truncationLift, profile, ite_eq_left (by decide +kernel : (0 : Rational) ≤ 1 / 2)]
      apply Point.ext
      · rfl
      · change 1 * (1 - time) = 1 - time
        ring1
    exact equal.trans shape.symm
  · change truncationLift (affineCombination (1 - time) ⟨1 / 2, 0⟩
      time ⟨saved.lower.interval.lower, 0⟩) = _
    have shape : affineCombination (1 - time) ⟨1 / 2, 0⟩ time ⟨saved.lower.interval.lower, 0⟩ =
        ⟨(1 - time) * (1 / 2) + time * saved.lower.interval.lower, 0⟩ := by
      apply Point.ext
      · rfl
      · change (1 - time) * 0 + time * 0 = (0 : Rational)
        ring1
    rw [shape, truncationLift_bottom]
    exact shape.symm

/-- The original segment has its constant physical velocity and zero acceleration at every unit tag. -/
public theorem jets_eq (side : StraightSide)
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (side.corner saved proper))
    (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    jet.first.tangent time = ⟨(side.finish saved).x - side.start.x, (side.finish saved).y - side.start.y⟩ ∧
      jet.second.tangent time = 0 := by
  let start : Canonical := ⟨side.start.x, side.start.y⟩
  let finish : Canonical := ⟨(side.finish saved).x, (side.finish saved).y⟩
  let segment := Line.segment start finish
  let first := Differential.ofCurve segment
  let speed := finish - start
  have position (input : Rational) (lower : 0 ≤ input) (upper : input ≤ 1) :
      segment.denominatorAt input ≠ 0 ∧ jet.curve.denominatorAt input ≠ 0 ∧
        jet.curve.point input = segment.point input := by
    refine ⟨Line.segment_defined start finish input, jet.defined input lower upper, ?_⟩
    have original := Sewing.EdgeJet.point _ (side.corner saved proper) jet input lower upper
    change jet.curve.point input =
      ⟨((saved.sewnDiskLayout proper).boundaryCurve (side.slot saved proper) input).x,
        ((saved.sewnDiskLayout proper).boundaryCurve (side.slot saved proper) input).y⟩ at original
    rw [original, side.point_eq saved proper input lower upper, Line.segment_point]
    apply Gaussian.Basic.ext <;> dsimp only [affineCombination, start, finish] <;> ring1
  have velocity (input : Rational) (lower : 0 ≤ input) (upper : input ≤ 1) :
      jet.first.tangent input = speed := by
    have tangent := Differential.tangent_eq_of_interval first jet.first 0 1 (by decide +kernel)
      position input (Line.segment_defined start finish input) (jet.defined input lower upper)
    rw [Line.segment_tangent start finish first input] at tangent
    exact tangent
  let constant := Line.segment speed speed
  let second := Differential.ofCurve constant
  have tangent (input : Rational) (lower : 0 ≤ input) (upper : input ≤ 1) :
      constant.denominatorAt input ≠ 0 ∧ jet.first.tangentCurve.denominatorAt input ≠ 0 ∧
        jet.first.tangentCurve.point input = constant.point input := by
    refine ⟨Line.segment_defined speed speed input,
      jet.first.tangentCurve_defined input (jet.defined input lower upper), ?_⟩
    rw [jet.first.tangentCurve_point, velocity input lower upper, Line.segment_point]
    apply Gaussian.Basic.ext <;> ring1
  have acceleration := Differential.tangent_eq_of_interval second jet.second 0 1 (by decide +kernel)
    tangent time (Line.segment_defined speed speed time)
    (jet.first.tangentCurve_defined time (jet.defined time before after))
  rw [Line.segment_tangent speed speed second time] at acceleration
  exact ⟨velocity time before after, acceleration.trans (by ring1)⟩

/-- The true horizontal rate at a sewn unit tag is the original directed rate times the actual clock speed. -/
private theorem horizontalCoefficient_eq (side : StraightSide)
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (side.corner saved proper))
    (grid : Quadrature) (span : Bounds) (direction ordinate : Rational)
    (first : side.start = ⟨direction * span.lower, ordinate⟩)
    (last : side.finish saved = ⟨direction * span.upper, ordinate⟩)
    (unitDirection : direction ^ 2 = 1) (nonzero : span.width ≠ 0)
    (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    jet.smoothCoefficient (polynomialConnection height) grid time / grid.fullTurnDenominator =
      span.width * HeightTrim.horizontalCoefficient grid direction
        (direction * (span.lower + span.width * time)) ordinate := by
  let layout := saved.sewnDiskLayout proper
  let mapped := span.lower + span.width * time
  let physical : Point Rational := ⟨direction * mapped, ordinate⟩
  let velocity : Point Rational := ⟨direction, 0⟩
  let zero : Point Rational := ⟨0, 0⟩
  have place : affineCombination (1 - time) side.start time (side.finish saved) = physical := by
    rw [first, last]
    apply Point.ext <;> dsimp only [affineCombination, physical, mapped, Bounds.width] <;> ring1
  have original := Sewing.EdgeJet.point layout (side.corner saved proper) jet time before after
  change jet.curve.point time =
    ⟨(layout.boundaryCurve (side.slot saved proper) time).x, (layout.boundaryCurve (side.slot saved proper) time).y⟩
    at original
  rw [side.point_eq saved proper time before after, place] at original
  have jets := side.jets_eq saved proper jet time before after
  rw [first, last] at jets
  have tangent : jet.first.tangent time = ⟨span.width * velocity.x, span.width * velocity.y⟩ :=
    jets.1.trans (by apply Gaussian.Basic.ext <;> dsimp only [velocity, Bounds.width] <;> ring1)
  have acceleration : jet.second.tangent time =
      ⟨span.width * span.width * zero.x + 0 * velocity.x, span.width * span.width * zero.y + 0 * velocity.y⟩ :=
    jets.2.trans (by
      apply Gaussian.Basic.ext
      · change (0 : Rational) = span.width * span.width * 0 + 0 * direction
        ring1
      · change (0 : Rational) = span.width * span.width * 0 + 0 * 0
        ring1)
  unfold Sewing.EdgeJet.smoothCoefficient weightedTurningCoefficient
  rw [original, tangent, acceleration, HeightTrim.horizontalCoefficient_eq _ _ _ _ unitDirection]
  change _ * covariantTurningExpression (polynomialConnection height) physical
      ⟨span.width * velocity.x, span.width * velocity.y⟩ ⟨span.width * velocity.x, span.width * velocity.y⟩
      ⟨span.width * span.width * zero.x + 0 * velocity.x, span.width * span.width * zero.y + 0 * velocity.y⟩ /
      grid.fullTurnDenominator = _
  rw [covariantTurningExpression_reparameterization _ _ _ _ span.width 0 nonzero]
  simp only [-eq_self, -iff_self, Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Carry the genuine horizontal observation to its original directed extent with the same tags. -/
public theorem horizontal_read (side : StraightSide)
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (side.corner saved proper))
    (grid clock : Quadrature) (span : Bounds) (direction ordinate : Rational)
    (first : side.start = ⟨direction * span.lower, ordinate⟩)
    (last : side.finish saved = ⟨direction * span.upper, ordinate⟩)
    (unitDirection : direction ^ 2 = 1) (nonzero : span.width ≠ 0) :
    Clock.taggedReading clock.cells (jet.smoothCoefficient (polynomialConnection height) grid) /
      grid.fullTurnDenominator = readHorizontal grid direction ordinate span clock.depth := by
  let read := fun time => HeightTrim.horizontalCoefficient grid direction (direction * time) ordinate
  let transport := fun time => span.lower + span.width * time
  rw [← Clock.taggedReading_div]
  have same := Clock.taggedReading_congr clock.cells
    (first := fun time => jet.smoothCoefficient (polynomialConnection height) grid time / grid.fullTurnDenominator)
    (last := fun time => span.width * read (transport time)) (fun cell member => by
      have inside := (clock.contained member).1
      exact side.horizontalCoefficient_eq saved proper jet grid span direction ordinate first last unitDirection
        nonzero cell.start inside.1 inside.2)
  have scalar (cells : List Clock) :
      Clock.taggedReading cells (fun time => span.width * read (transport time)) =
        span.width * Clock.taggedReading cells (fun time => read (transport time)) := by
    unfold Clock.taggedReading
    calc
      _ = (cells.map fun cell => (cell.signedLength * read (transport cell.start)) * span.width).sum := by
        apply sum_congr
        intro cell _
        ring1
      _ = (cells.map fun cell => cell.signedLength * read (transport cell.start)).sum * span.width :=
        sum_mul_right _ _ _
      _ = _ := by ring1
  have start : transport unit.lower = span.lower := by dsimp only [transport, unit]; ring1
  have finish : transport unit.upper = span.upper := by dsimp only [transport, unit, Bounds.width]; ring1
  rw [same, scalar, clock.cells_eq]
  exact (Clock.taggedReading_dyadic_affine unit span clock.depth read span.lower span.width start finish).symm

/-- The original descending left edge is a geodesic at every native tag. -/
public theorem left_coefficient_zero
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (StraightSide.left.corner saved proper))
    (grid : Quadrature) (time : Rational) (before : 0 ≤ time) (after : time ≤ 1) :
    jet.smoothCoefficient (polynomialConnection height) grid time = 0 := by
  let layout := saved.sewnDiskLayout proper
  let side := StraightSide.left
  have original := Sewing.EdgeJet.point layout (side.corner saved proper) jet time before after
  change jet.curve.point time =
    ⟨(layout.boundaryCurve (side.slot saved proper) time).x, (layout.boundaryCurve (side.slot saved proper) time).y⟩
    at original
  rw [side.point_eq saved proper time before after] at original
  have tangent : jet.first.tangent time = ⟨0, -1⟩ := (side.jets_eq saved proper jet time before after).1.trans
    (by change (⟨0 - 0, 0 - 1⟩ : Canonical) = _; decide +kernel)
  unfold Sewing.EdgeJet.smoothCoefficient weightedTurningCoefficient
  rw [original, tangent, (side.jets_eq saved proper jet time before after).2]
  have position : affineCombination (1 - time) side.start time (side.finish saved) =
      (⟨0, 1 - time⟩ : Point Rational) := by
    apply Point.ext <;> dsimp only [affineCombination, side, start, finish] <;> ring1
  rw [position]
  change _ * covariantTurningExpression (polynomialConnection height) ⟨0, 1 - time⟩
    ⟨0, -1⟩ ⟨0, -1⟩ ⟨0, 0⟩ = 0
  rw [leftSideCoefficient_eq_zero]
  ring1

/-- The retained native left edge adds exactly zero to the signed smooth boundary sum. -/
public theorem left_read_zero
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (StraightSide.left.corner saved proper))
    (grid clock : Quadrature) :
    Clock.taggedReading clock.cells (jet.smoothCoefficient (polynomialConnection height) grid) = 0 := by
  rw [Clock.taggedReading_congr clock.cells
    (first := jet.smoothCoefficient (polynomialConnection height) grid)
    (last := fun _ => 0) (fun cell member => by
      have inside := (clock.contained member).1
      exact left_coefficient_zero saved proper jet grid cell.start inside.1 inside.2)]
  unfold Clock.taggedReading
  calc
    _ = (clock.cells.map fun _ => (0 : Rational)).sum := by
      apply sum_congr
      intro cell _
      exact Rat.Fraction.Field.mul_zero_direct cell.signedLength
    _ = _ := sum_zero clock.cells

/-- The original part of the bottom edge on the left side of the retained sewing seam. -/
@[expose] public def bottomLeftSpan : Bounds := ⟨0, 1 / 2, by decide +kernel⟩

/-- The original bottom edge continues from the seam to the exact cap. -/
@[expose] public def bottomRightSpan : Bounds :=
  ⟨1 / 2, saved.lower.interval.lower, saved.refines.1.1⟩

/-- The native lower-left occurrence keeps the original sign and half-width. -/
public theorem bottomLeft_read
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (StraightSide.bottomLeft.corner saved proper))
    (grid clock : Quadrature) :
    Clock.taggedReading clock.cells (jet.smoothCoefficient (polynomialConnection height) grid) /
      grid.fullTurnDenominator = readHorizontal grid 1 0 bottomLeftSpan clock.depth :=
  StraightSide.bottomLeft.horizontal_read saved proper jet grid clock bottomLeftSpan 1 0
    (by decide +kernel) (by change (⟨1 / 2, 0⟩ : Point Rational) = _; decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The native lower-right occurrence retains the original cap endpoint and its exact extent. -/
public theorem bottomRight_read
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (StraightSide.bottomRight.corner saved proper))
    (grid clock : Quadrature) :
    Clock.taggedReading clock.cells (jet.smoothCoefficient (polynomialConnection height) grid) /
      grid.fullTurnDenominator = readHorizontal grid 1 0 (bottomRightSpan saved) clock.depth :=
  StraightSide.bottomRight.horizontal_read saved proper jet grid clock (bottomRightSpan saved) 1 0
    (by change (⟨1 / 2, 0⟩ : Point Rational) = ⟨1 * (1 / 2), 0⟩; decide +kernel)
    (by
      apply Point.ext
      · change saved.lower.interval.lower = 1 * saved.lower.interval.lower
        ring1
      · rfl)
    (by decide +kernel) (Arithmetic.sub_pos_direct proper).ne'

/-- The native top occurrence retains the original leftwards orientation and the exact top meet. -/
public theorem top_read
    (jet : Sewing.EdgeJet (saved.sewnDiskLayout proper) (StraightSide.top.corner saved proper))
    (grid clock : Quadrature) :
    Clock.taggedReading clock.cells (jet.smoothCoefficient (polynomialConnection height) grid) /
      grid.fullTurnDenominator = readHorizontal grid (-1) 1 topSpan clock.depth :=
  StraightSide.top.horizontal_read saved proper jet grid clock topSpan (-1) 1
    (by decide +kernel) (by change (⟨0, 1⟩ : Point Rational) = _; decide +kernel)
    (by decide +kernel) (by decide +kernel)

end StraightSide

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
