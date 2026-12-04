module

public import Purelib.Geometry.Plane.Metric.Turning.Axis
public import Purelib.Integration.Partition.Interval.Reading.Split
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Tactic.Ring

/-! # Exact affine restriction of an intrinsic corner clock -/

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
  (Quadrature span)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

/-- Restrict the original affine turning form to two original points of its connector.

The subclock evaluates the same direction at its affine image and scales
the original tangent by the signed length of the requested clock interval.
-/
public theorem affineTurningForm_restrict (form : Gram Rational) (first last : Point Rational)
    (start finish time : Rational) :
    let curve := fun tag => affineCombination (1 - tag) first tag last
    form.affineTurningForm (curve start) (curve finish) time =
      (finish - start) * form.affineTurningForm first last (start + (finish - start) * time) := by
  let curve := fun tag => affineCombination (1 - tag) first tag last
  let tag := start + (finish - start) * time
  have pointRead : affineCombination (1 - time) (curve start) time (curve finish) = curve tag := by
    apply Point.ext <;> dsimp only [affineCombination, curve, tag] <;> ring1
  have numerator :
      positionDeterminant (curve tag) ⟨(curve finish).x - (curve start).x, (curve finish).y - (curve start).y⟩ =
        (finish - start) * positionDeterminant (curve tag) ⟨last.x - first.x, last.y - first.y⟩ := by
    dsimp only [positionDeterminant, affineCombination, curve, tag]
    ring1
  change form.affineTurningForm (curve start) (curve finish) time =
    (finish - start) * form.affineTurningForm first last tag
  unfold affineTurningForm turningForm
  rw [pointRead, numerator, Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct,
    Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Read one original connector subspan with its exact transported dyadic weights.

The retained independent corner clock is affine-reindexed onto the
chosen original interval. Its metric and normalization remain unchanged.
-/
public theorem affineCornerReading_restrict (form : Gram Rational) (grid clock : Quadrature)
    (first last : Point Rational) {start finish : Rational} (ordered : start ≤ finish) :
    let curve := fun tag => affineCombination (1 - tag) first tag last
    form.affineCornerReading grid clock (curve start) (curve finish) =
      Cell.taggedReading (Cell.dyadic ⟨start, finish, ordered⟩ clock.depth)
        (fun time => grid.density form.determinant * form.affineTurningForm first last time) /
      grid.fullTurnDenominator := by
  let weight := grid.density form.determinant
  let rate := fun tag => weight * form.affineTurningForm first last tag
  let curve := fun tag => affineCombination (1 - tag) first tag last
  let segment : Bounds := ⟨start, finish, ordered⟩
  let scale := finish - start
  have firstEndpoint : start + scale * span.lower = segment.lower := by
    dsimp only [span, segment]
    ring1
  have lastEndpoint : start + scale * span.upper = segment.upper := by
    dsimp only [span, segment, scale]
    ring1
  have mapped := Cell.taggedReading_dyadic_affine span segment clock.depth rate start scale
    firstEndpoint lastEndpoint
  unfold affineCornerReading
  rw [mapped, clock.cells_eq]
  apply congrArg (fun numerator : Rational => numerator / grid.fullTurnDenominator)
  have scaled := Cell.taggedReading_linear (Cell.dyadic span clock.depth) scale
    (fun tag => rate (start + scale * tag)) (fun _ => 0)
  have zero : Cell.taggedReading (Cell.dyadic span clock.depth) (fun _ => 0) = 0 := by
    have values := (Cell.dyadic_chain span clock.depth).taggedReading_bounds
      (Cell.dyadic_ordered span clock.depth) (fun _ => 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    rw [Purelib.Data.Rat.Fraction.Field.mul_zero_direct] at values
    exact Basic.le_antisymm _ _ values.2 values.1
  rw [zero, add_zero] at scaled
  rw [← scaled]
  apply Cell.taggedReading_congr
  intro cell _
  change weight * form.affineTurningForm (curve start) (curve finish) cell.start =
    scale * (weight * form.affineTurningForm first last (start + scale * cell.start)) + 0
  rw [affineTurningForm_restrict]
  dsimp only [scale]
  ring1

end Purelib.Geometry.Plane.Metric.Gram
