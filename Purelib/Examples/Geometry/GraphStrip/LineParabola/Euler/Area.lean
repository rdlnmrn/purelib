module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.Angles
public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.Metric
public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Topology.Exterior
import Purelib.Tactic.Ring

/-! # Genuine whole-region physical curvature readings through their exact vertical fibres -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (ordinate)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
open Purelib.Integration.Partition renaming Interval → Clock

open Purelib.Examples.Geometry.GraphStrip.LineParabola.Topology (height)

/-- Every original graph tag on the safe left interval lies in the original extent. -/
public theorem left_inside (candidate : Cut crossing) {x : Rational} (inside : (leftSpan candidate).Contains x) :
    extent.Contains x :=
  let kept := crossing.bracket_inside candidate.depth
  ⟨inside.1, inside.2.trans ((middleSpan candidate).valid.trans kept.2)⟩

/-- Every original graph tag on the safe right interval lies in the original extent. -/
public theorem right_inside (candidate : Cut crossing) {x : Rational} (inside : (rightSpan candidate).Contains x) :
    extent.Contains x :=
  let kept := crossing.bracket_inside candidate.depth
  ⟨(kept.1.trans (middleSpan candidate).valid).trans inside.1, inside.2⟩

/-- Every original tag in the middle fibre window lies in the actual original extent. -/
public theorem middle_inside (candidate : Cut crossing) {x : Rational} (inside : (middleSpan candidate).Contains x) :
    extent.Contains x :=
  let kept := crossing.bracket_inside candidate.depth
  ⟨kept.1.trans inside.1, inside.2.trans kept.2⟩

/-- The original physical vertical fibre from the lower wall to the true envelope height. -/
@[expose] public def physicalFibre (x : Rational) : Rational :=
  Clock.taggedReading [⟨0, height x⟩] (fun y => density ⟨x, y⟩)

/-- The original actual fibre sample equals the genuine vertically constant ambient curvature reading. -/
public theorem physicalFibre_read (x : Rational) (inside : extent.Contains x) :
    physicalFibre x = FirstAxis.fibre height x := by
  have tag : Box.unit.Contains ⟨x, 0⟩ := by
    change 0 ≤ x ∧ x ≤ 1 ∧ (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1
    exact ⟨inside.1, inside.2, by decide +kernel, by decide +kernel⟩
  unfold physicalFibre
  change (height x - 0) * density ⟨x, 0⟩ + 0 = _
  rw [density_read _ tag]
  dsimp only [FirstAxis.fibre, FirstAxis.reciprocal]
  rw [show ((1 + x) ^ 2)⁻¹ = (1 + x)⁻¹ ^ 2 by
    calc
      _ = ((1 + x) * (1 + x))⁻¹ := congrArg (fun value : Rational => value⁻¹) (by ring1)
      _ = _ := by rw [Fraction.Field.inv_mul_direct]; ring1]
  ring1

/-- Retain the actual Gaussian curvature on all original vertical fibres at the supplied horizontal tags. -/
@[expose] public def areaRead (span : Bounds) (depth : Nat) : Rational :=
  Clock.taggedReading (Clock.dyadic span depth) physicalFibre

/-- The independently read whole-region curvature outside the enclosure uses precisely the original line. -/
public theorem leftArea (candidate : Cut crossing) (depth : Nat) :
    areaRead (leftSpan candidate) depth =
      Clock.taggedReading (Clock.dyadic (leftSpan candidate) depth) (FirstAxis.fibre (ordinate line)) := by
  unfold areaRead
  apply Clock.taggedReading_congr
  intro cell member
  have inside := (Clock.dyadic_contained (leftSpan candidate) depth member).1
  rw [physicalFibre_read _ (left_inside candidate inside)]
  unfold FirstAxis.fibre
  rw [Topology.height_before candidate.depth (left_inside candidate inside) inside.2]

/-- The independently read whole-region curvature outside the enclosure uses precisely the original parabola. -/
public theorem rightArea (candidate : Cut crossing) (depth : Nat) :
    areaRead (rightSpan candidate) depth =
      Clock.taggedReading (Clock.dyadic (rightSpan candidate) depth) (FirstAxis.fibre (ordinate parabola)) := by
  unfold areaRead
  apply Clock.taggedReading_congr
  intro cell member
  have inside := (Clock.dyadic_contained (rightSpan candidate) depth member).1
  rw [physicalFibre_read _ (right_inside candidate inside)]
  unfold FirstAxis.fibre
  rw [Topology.height_after candidate.depth (right_inside candidate inside) inside.1]

/-- Every original physical fibre has nonnegative curvature total bounded by one. -/
private theorem physicalFibre_bounds (x : Rational) (inside : extent.Contains x) :
    0 ≤ physicalFibre x ∧ physicalFibre x ≤ 1 := by
  rw [physicalFibre_read x inside]
  let scale := FirstAxis.reciprocal x
  have bounds := FirstAxis.reciprocal_bounds inside.1
  have size := Topology.height_bounds inside
  have positive := (by decide +kernel : (0 : Rational) ≤ 1 / 4).trans size.1
  have upper := size.2.trans (by decide +kernel : (3 / 4 : Rational) ≤ 1)
  have square := (Arithmetic.pow_le_pow_direct bounds.1.le bounds.2 2).trans_eq
    (by decide +kernel : (1 : Rational) ^ 2 = 1)
  exact ⟨Arithmetic.mul_nonneg_direct positive (Arithmetic.sq_nonneg_direct scale),
    (Arithmetic.mul_le_mul_direct upper square (Arithmetic.sq_nonneg_direct scale)
      (by decide +kernel)).trans_eq (by decide +kernel)⟩

/-- The actual middle physical curvature still uses the exact envelope and costs at most its width. -/
public theorem middleArea (candidate : Cut crossing) (depth : Nat) :
    0 ≤ areaRead (middleSpan candidate) depth ∧
      areaRead (middleSpan candidate) depth ≤ (middleSpan candidate).width := by
  let span := middleSpan candidate
  have paid := (Clock.dyadic_chain span depth).taggedReading_bounds (Clock.dyadic_ordered span depth)
    physicalFibre (fun cell member => physicalFibre_bounds cell.start
      (middle_inside candidate (Clock.dyadic_contained span depth member).1))
  exact ⟨((by ring1 : (0 : Rational) = (span.upper - span.lower) * 0).trans_le paid.1),
    paid.2.trans_eq (by change (span.upper - span.lower) * 1 = span.upper - span.lower; ring1)⟩

end Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler
