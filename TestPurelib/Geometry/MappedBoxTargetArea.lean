module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison
import Purelib.Geometry.Plane.Metric.Curvature.Area.Bank.CCL

/-! Ordinary-import checks of the independently seeded target area banks. -/

namespace TestPurelib.Geometry.MappedBoxTargetArea

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Examples.RationalFunctions.MappedBoxSewing
open Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison.Target
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric.Curvature.Values

example : (imageBox 0).xLower = 0 ∧ (imageBox 0).xUpper = 1 / 2 ∧
    (imageBox 0).yLower = 0 ∧ (imageBox 0).yUpper = 1 ∧
    (imageBox 1).xLower = 1 / 2 ∧ (imageBox 1).xUpper = 1 ∧
    (imageBox 1).yLower = 0 ∧ (imageBox 1).yUpper = 1 := imageBox_coordinates

private theorem first_x : (rootPoint 0).x = 0 := imageBox_coordinates.1
private theorem second_x : (rootPoint 1).x = 1 / 2 := imageBox_coordinates.2.2.2.2.1

example : (rootValues 0).data.form.determinant = 1 := by
  have actual := (congrArg (fun form => form.determinant) (rootValues 0).data.form_eq).trans
    (metric_determinant (rootPoint 0) (admitted 0 (rootPoint 0) (root_inside 0)))
  rewrite [first_x] at actual
  exact actual.trans (by decide)

example : (rootValues 1).data.form.determinant = (1 + (1 / 2 : Rational)) ^ 4 := by
  have actual := (congrArg (fun form => form.determinant) (rootValues 1).data.form_eq).trans
    (metric_determinant (rootPoint 1) (admitted 1 (rootPoint 1) (root_inside 1)))
  rewrite [second_x] at actual
  exact actual

example : (rootValues 0).curvature.gaussian = 1 := by
  have positive : (0 : Rational) < 1 + (rootPoint 0).x :=
    (by decide : (0 : Rational) < 1).trans_le (affine_lower 0 (rootPoint 0) (root_inside 0))
  have actual := metric_gaussian (rootPoint 0) _ (rootValues 0) positive
  rewrite [first_x] at actual
  exact actual.trans (by decide)

example : (rootValues 1).curvature.gaussian = 1 / (1 + (1 / 2 : Rational)) ^ 4 := by
  have positive : (0 : Rational) < 1 + (rootPoint 1).x :=
    (by decide : (0 : Rational) < 1).trans_le (affine_lower 1 (rootPoint 1) (root_inside 1))
  have actual := metric_gaussian (rootPoint 1) _ (rootValues 1) positive
  rewrite [second_x] at actual
  exact actual

example := rootValues_original 0
example := rootValues_original 1
example := rootSample_original 0
example := rootSample_original 1
example := physical_original 0
example := physical_original 1
example : (physical 0).bank.samples.map Area.Sample.box = [imageBox 0] := physical_boxes 0
example : (physical 1).bank.samples.map Area.Sample.box = [imageBox 1] := physical_boxes 1

example := admitted 0
example := admitted 1
example := denominator_floors 0
example := denominator_floors 1
example := metric_floor 0
example := metric_floor 1
example := local_bounds 0
example := local_bounds 1
example := readings 0 (rootPoint 0) (admitted 0 (rootPoint 0) (root_inside 0))
  (rootValues 0) (root_inside 0)
example := readings 1 (rootPoint 1) (admitted 1 (rootPoint 1) (root_inside 1))
  (rootValues 1) (root_inside 1)
example : 0 < density (rootPoint 0) := density_positive 0 (rootPoint 0) (root_inside 0)
example : 0 < density (rootPoint 1) := density_positive 1 (rootPoint 1) (root_inside 1)
example := density_square (rootPoint 0) (admitted 0 (rootPoint 0) (root_inside 0)) (rootValues 0)
example := density_square (rootPoint 1) (admitted 1 (rootPoint 1) (root_inside 1)) (rootValues 1)

example := firstRequest_original 0
example := firstRequest_original 1
example := laterRequest_original 0
example := laterRequest_original 1
example := later_first 0
example := later_first 1
example := later_last 0
example := later_last 1
example : (laterRequest 0).last.val.bank.bound.width < (1 / 2 : Rational) := (laterRequest 0).accurate
example : (laterRequest 1).last.val.bank.bound.width < (1 / 2 : Rational) := (laterRequest 1).accurate

/-- A mixed bit and accuracy request on the later target bank still bounds the signed sum of the first. -/
example (cell : Fin 2) (count : Nat) (tail : Purelib.Data.Gaussian.Basic.Canonical) :=
  let saved := (laterRequest cell).last
  let cursor := Area.Bank.On.cursor (admitted cell) (local_bounds cell).2 (physical cell) saved
  Area.Bank.On.cursor_signed (admitted cell) (local_bounds cell).2 (physical cell) saved
    (firstRequest cell).last (cursor.cursor.request 1 (by decide) count) (tail := tail)

/-- Every physical integral admitted by the later bank has the raw word returned at the requested count. -/
example (cell : Fin 2) (count : Nat) :=
  let saved := (laterRequest cell).last
  let raw := Area.Bank.On.canonicalPrefix (admitted cell) (local_bounds cell).2 (physical cell) saved count
  @Area.Bank.On.prefix_represents _ _ _ _ _ _ _ (admitted cell) (local_bounds cell).2 (physical cell) saved raw.last

end TestPurelib.Geometry.MappedBoxTargetArea
