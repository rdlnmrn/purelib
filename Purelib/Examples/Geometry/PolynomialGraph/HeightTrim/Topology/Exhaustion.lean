module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Truncation
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite exhaustive topology of the original nonrational height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat.Geometric.Depth (rateDepth rateDepth_sufficient)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialPosition polynomialCoordinates polynomialPosition_coordinates)

/-- The exact atlas map composes the original polynomial immersion with its finite truncation transport.

The selected original bottom marker specifies the truncation of the
original ambient trim. Both physical and parameter memberships are
preserved in both directions inside that region.
-/
public theorem truncationChart {depth : Nat} (saved : Slab unit depth) :
    Chart (fun point => polynomialPosition height 2 (truncationLift point))
      (fun point => truncationLower (polynomialCoordinates 2 point))
      (fun point => saved.truncationBox.Contains ⟨point.x, point.y⟩)
      (fun point => Trimmed point ∧ (polynomialCoordinates 2 point).x ≤ saved.lower.interval.lower) where
  image_mem point inside := by
    rw [Purelib.Geometry.Surfaces.Implicit.Graph.polynomialCoordinates_position]
    exact saved.truncationLift_inside point inside
  coordinates_mem point inside := by
    have readback := polynomialPosition_coordinates height 2 point inside.1.1.1
    exact saved.truncationLower_inside _ ⟨readback.symm ▸ inside.1, inside.2⟩
  coordinates_position point inside := by
    rw [Purelib.Geometry.Surfaces.Implicit.Graph.polynomialCoordinates_position]
    exact (saved.truncation_roundtrip point inside.2.1).1
  position_coordinates point inside := by
    rw [(saved.truncation_roundtrip (polynomialCoordinates 2 point) inside.2).2]
    exact polynomialPosition_coordinates height 2 point inside.1.1.1

/-- Every later retained finite disk contains every original point in an earlier such disk. -/
public theorem truncated_mono {left right : Nat} (first : Slab unit left) (last : Slab unit right)
    (later : left ≤ right) {point : Point Rational} (inside : first.Truncated point) : last.Truncated point :=
  ⟨inside.1, inside.2.trans (first.bottomBracket_refines last later).1⟩

/-- A rational point of the original region has a strict bottom-fiber gap from the nonrational meet. -/
private theorem bottomGap_pos (point : Point Rational)
    (inside : Trimmed (polynomialPosition height 2 point)) : 0 < 1 / 2 - fiber 0 point.x := by
  have actual := (trimmed_position point).mp inside
  have below := (fiber_le_of_y_le point.x actual.1.2.2.1).trans actual.2
  have strict : fiber 0 point.x < 1 / 2 := ⟨below, fun reverse =>
    no_bottom_meet point.x (Basic.le_antisymm _ _ below reverse)⟩
  exact Arithmetic.sub_pos_direct strict

/-- The original bottom polynomial varies by at most twice a positive abscissa displacement in the unit square. -/
private theorem bottomGap_order {x y : Rational} (inside : x ≤ y) (upper : y ≤ 1) :
    fiber 0 y - fiber 0 x ≤ 2 * (y - x) := by
  have total : y + x ≤ 2 :=
    (Arithmetic.add_le_add_direct upper (inside.trans upper)).trans_eq (by decide +kernel)
  calc
    _ = (y - x) * (y + x) := by unfold fiber; ring1
    _ ≤ (y - x) * 2 := Arithmetic.mul_le_mul_of_nonneg_left_direct total (Arithmetic.sub_nonneg_direct inside)
    _ = _ := by ring1

/-- Select a finite exact original disk containing any admitted rational point of the trim.

The strict original bottom height residual determines a sufficient
bisection budget. The executable result retains the original slab and
its independently checked membership, without a supplied root.
-/
public def truncationContaining (point : Point Rational)
    (inside : Trimmed (polynomialPosition height 2 point)) :
    (depth : Nat) × {saved : Slab unit depth // saved.Truncated point} := by
  let gap : Rational := 1 / 2 - fiber 0 point.x
  have gapPositive : 0 < gap := bottomGap_pos point inside
  have halfGapPositive := Field.div_pos_direct gapPositive (show (0 : Rational) < 2 by decide +kernel)
  let depth := rateDepth (1 / 2) 1 (gap / 2)
  let saved := Slab.atDepth unit ⟨le_rfl, le_rfl⟩ depth
  refine ⟨depth, saved, inside, Arithmetic.le_of_not_gt_direct fun missed => ?_⟩
  let high := saved.lower.interval.upper
  have heightBound : (1 / 2 : Rational) ≤ fiber 0 high := saved.lower.upper_eq ▸ saved.lower.above
  have actual := (trimmed_position point).mp inside
  have highUpper : high ≤ 1 := saved.refines.1.2
  have beforeHigh : point.x ≤ high := Arithmetic.le_of_not_gt_direct fun outside => by
    have highNonnegative : 0 ≤ high :=
      (show (0 : Rational) ≤ 1 / 2 by decide +kernel).trans
        (saved.refines.1.1.trans saved.lower.interval.valid)
    have rise := fiber_lt_of_x_lt (y := 0) le_rfl highNonnegative outside
    have bottom := (fiber_le_of_y_le point.x actual.1.2.2.1).trans actual.2
    exact rise.not_ge (bottom.trans heightBound)
  have difference : high - point.x ≤ saved.lower.interval.width :=
    Arithmetic.sub_le_sub_left_direct missed.le high
  have width : saved.lower.interval.width = (1 / 2 : Rational) ^ depth * (1 / 2) := by
    have retained := congrArg (fun value : Bracket (fiber unit.lower) (1 / 2) => value.interval.width)
      saved.lower_eq
    exact retained.trans (bracket_width unit.lower ⟨le_rfl, unit.valid⟩ depth)
  have resolution : (2 : Rational) * saved.lower.interval.width ≤ gap / 2 := by
    have paid := rateDepth_sufficient (rate := (1 / 2 : Rational)) (width := 1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) halfGapPositive
    have rescale (value : Rational) : (2 : Rational) * (value * (1 / 2)) = value * 1 := by
      calc
        _ = value * (2 * (1 / 2)) := by ring1
        _ = _ := by rw [show (2 : Rational) * (1 / 2) = 1 by decide +kernel]
    rw [width, rescale]
    exact paid
  have tooSmall : gap ≤ gap / 2 :=
    (Arithmetic.sub_le_sub_right_direct heightBound _).trans
      ((bottomGap_order beforeHigh highUpper).trans
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct difference (by decide +kernel)).trans resolution))
  have strict : gap / 2 < gap := by
    apply (Field.div_lt_iff_pos (show (0 : Rational) < 2 by decide +kernel)).mpr
    have scale (value : Rational) : value + value = value * 2 := by ring1
    exact ((show (0 : Rational) + gap = gap by ring1).symm.trans_lt
      (Arithmetic.add_lt_add_right_direct gapPositive gap)).trans_eq (scale gap)
  exact strict.not_ge tooSmall

/-- Every actual rational point of the original ambient cut is covered by some certified original disk stage. -/
public def ambientTruncation (point : Purelib.LinearAlgebra.Coordinates3.Vector Rational) (inside : Trimmed point) :
    (depth : Nat) × {saved : Slab unit depth // (polynomialCoordinates 2 point).x ≤ saved.lower.interval.lower} := by
  let position := polynomialCoordinates 2 point
  have original := polynomialPosition_coordinates height 2 point inside.1.1
  let selected := truncationContaining position (original.symm ▸ inside)
  exact ⟨selected.1, selected.2.val, selected.2.property.2⟩

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
