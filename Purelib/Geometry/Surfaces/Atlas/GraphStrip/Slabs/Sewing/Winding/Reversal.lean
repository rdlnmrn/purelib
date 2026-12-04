module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Frame
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Winding
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Geodesic
import Purelib.RationalFunctions.Curve.Differential.Reversal
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Reversal of the original sewn tangent scans -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Preparation

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications}

/-- Scans of two original edge curves on opposite clocks have inverse lifted turns.

Both independent scanners clear their own original quotient denominators.
The ratio of those two positive factors transports the exact reversed
tangent to the original retained paths.
-/
public theorem tangentScan_inverse_of_reversed {first last : Corner layout.triangulation}
    (before : EdgeJet layout first) (after : EdgeJet layout last)
    (reverse : ∀ time : Rational, 0 ≤ time → time ≤ 1 → before.curve.denominatorAt (1 - time) ≠ 0 ∧
      after.curve.denominatorAt time ≠ 0 ∧ after.curve.point time = before.curve.point (1 - time))
    (left : Comparison before.tangentSource.edge 1)
    (right : Comparison after.tangentSource.edge 1) :
    right.traversal.turn = left.traversal.turn.inverse := by
  let source := before.first.tangentCurve
  let target := after.first.tangentCurve
  let scale (time : Rational) := (target.denominatorAt time).normSq /
    (source.denominatorAt (1 - time)).normSq
  let phase : Pair Rational 1 := ⟨-1, 0⟩
  have phaseNonzero : phase ≠ 0 := fun zero =>
    (show (-1 : Rational) ≠ 0 by decide +kernel) (congrArg Pair.re zero)
  have leftUnit := Boundary.comparison_unit before.tangentSource left
  have rightUnit := Boundary.comparison_unit after.tangentSource right
  have proper : right.interval.lower < right.interval.upper := by
    rw [rightUnit.1, rightUnit.2]
    decide +kernel
  have initial : 1 - right.interval.lower = left.interval.upper := by
    rw [rightUnit.1, leftUnit.2]
    decide +kernel
  have terminal : 1 - right.interval.upper = left.interval.lower := by
    rw [rightUnit.2, leftUnit.1]
    decide +kernel
  have original (time : Rational) (inside : right.interval.Contains time) :
      source.denominatorAt (1 - time) ≠ 0 ∧ target.denominatorAt time ≠ 0 ∧
      target.point time = -source.point (1 - time) := by
    have lower : 0 ≤ time := rightUnit.1 ▸ inside.1
    have upper : time ≤ 1 := rightUnit.2 ▸ inside.2
    have original := reverse time lower upper
    refine ⟨before.first.tangentCurve_defined _ original.1,
      after.first.tangentCurve_defined _ original.2.1, ?_⟩
    dsimp only [target, source]
    rw [before.first.tangentCurve_point, after.first.tangentCurve_point]
    exact RationalCurve.Differential.tangent_of_interval_reversal before.first after.first reverse time lower upper
  have positive (time : Rational) (inside : right.interval.Contains time) : 0 < scale time :=
    Field.div_pos_direct (after.tangentSource.scale_positive _ (original time inside).2.1)
      (before.tangentSource.scale_positive _ (original time inside).1)
  refine (left.reflected_similarity_readings right proper 1 initial terminal phase phaseNonzero scale positive ?_).1
  intro time inside
  have read := original time inside
  rw [after.tangentSource.value_eq 1 time read.2.1,
    before.tangentSource.value_eq 1 (1 - time) read.1]
  change Pair.scale ((target.denominatorAt time).normSq)
    (⟨(target.point time).re, (target.point time).im⟩ : Pair Rational 1) =
      Pair.scale (scale time) (phase * Pair.scale (source.denominatorAt (1 - time)).normSq
        ⟨(source.point (1 - time)).re, (source.point (1 - time)).im⟩)
  rw [read.2.2, Pair.mul_scale, Pair.scale_scale]
  have denominator := (before.tangentSource.scale_positive _ read.1).ne'
  have clear : scale time * (source.denominatorAt (1 - time)).normSq =
      (target.denominatorAt time).normSq := Fraction.Field.div_mul_cancel_of_ne _ _ denominator
  rw [clear]
  apply congrArg (Pair.scale (target.denominatorAt time).normSq)
  apply Pair.ext
  · change -(source.point (1 - time)).re = (-1) * (source.point (1 - time)).re -
      1 * 0 * (source.point (1 - time)).im
    ring1
  · change -(source.point (1 - time)).im = (-1) * (source.point (1 - time)).im +
      0 * (source.point (1 - time)).re
    ring1

/-- The genuine opposite occurrences of an accepted seam have inverse turns on their original scans. -/
public theorem tangentScan_inverse (prepared : layout.Preparation identifications)
    (accepted : prepared.Accepted) {first last : Corner layout.triangulation}
    (mate : layout.incidence.property.mate first = some last)
    (before : EdgeJet layout first) (after : EdgeJet layout last)
    (left : Comparison before.tangentSource.edge 1)
    (right : Comparison after.tangentSource.edge 1) :
    right.traversal.turn = left.traversal.turn.inverse :=
  tangentScan_inverse_of_reversed before after (prepared.edgeJets_reversed accepted mate before after) left right

/-- The same two original diagonal quotient curves reverse on the original unit clock. -/
private theorem diagonalCurves_reverse (bank : Fin bankCount) (cell : (layout.banks bank).Cell)
    (before : EdgeJet layout (layout.cellDiagonal bank cell false))
    (after : EdgeJet layout (layout.cellDiagonal bank cell true))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    before.curve.denominatorAt (1 - time) ≠ 0 ∧ after.curve.denominatorAt time ≠ 0 ∧
      after.curve.point time = before.curve.point (1 - time) := by
  have earliest := Arithmetic.sub_nonneg_direct upper
  have latest : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  refine ⟨before.defined _ earliest latest, after.defined _ lower upper, ?_⟩
  rw [EdgeJet.point layout _ before _ earliest latest, EdgeJet.point layout _ after _ lower upper,
    layout.edgePoint_cellDiagonal_reverse bank cell time]

/-- The two actual diagonal tangents reverse along their original opposite clocks. -/
public theorem cellDiagonal_tangent_reverse (bank : Fin bankCount) (cell : (layout.banks bank).Cell)
    (before : EdgeJet layout (layout.cellDiagonal bank cell false))
    (after : EdgeJet layout (layout.cellDiagonal bank cell true))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    after.first.tangent time = -before.first.tangent (1 - time) :=
  RationalCurve.Differential.tangent_of_interval_reversal before.first after.first
    (diagonalCurves_reverse bank cell before after) time lower upper

/-- The two actual diagonal occurrences in one slab cell have inverse turns on their original scans. -/
public theorem cellDiagonalScan_inverse (bank : Fin bankCount) (cell : (layout.banks bank).Cell)
    (before : EdgeJet layout (layout.cellDiagonal bank cell false))
    (after : EdgeJet layout (layout.cellDiagonal bank cell true))
    (left : Comparison before.tangentSource.edge 1)
    (right : Comparison after.tangentSource.edge 1) :
    right.traversal.turn = left.traversal.turn.inverse :=
  tangentScan_inverse_of_reversed before after (diagonalCurves_reverse bank cell before after) left right

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Preparation
