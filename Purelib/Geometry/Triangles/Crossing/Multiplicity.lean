module

public import Purelib.Geometry.Triangles.Crossing

/-! # Signed multiplicity of an original triangle crossing

Away from the three original closed edges, the horizontal-ray crossing is
determined exactly by the three original side signs.
-/

public section

namespace Purelib.Geometry.Triangles.Crossing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point

/-- Classify the signed crossing away from the original closed edges.

The result is one for three strictly positive side readings, negative one
for three strictly negative readings, and zero otherwise. The hypotheses
exclude only the finite edges, including endpoints; degenerate triangles and
query-height ties remain admitted.
-/
theorem triangle_multiplicity (point first second third : Point Rational)
    (firstAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) first time second = point)
    (secondAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) second time third = point)
    (thirdAvoid : ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) third time first = point) :
    triangle point first second third =
      if 0 < side point first second ∧ 0 < side point second third ∧
          0 < side point third first then 1
      else if side point first second < 0 ∧ side point second third < 0 ∧
          side point third first < 0 then -1 else 0 := by
  by_cases positive : 0 < side point first second ∧ 0 < side point second third ∧
      0 < side point third first
  · rw [ite_eq_left positive]
    exact triangle_of_positive_sides point first second third positive.1 positive.2.1 positive.2.2
  · rw [ite_eq_right positive]
    by_cases negative : side point first second < 0 ∧ side point second third < 0 ∧
        side point third first < 0
    · rw [ite_eq_left negative]
      exact triangle_of_negative_sides point first second third negative.1 negative.2.1 negative.2.2
    · rw [ite_eq_right negative]
      by_cases zero : triangle point first second third = 0
      · exact zero
      · cases strict_sides_of_crossing_avoiding_edges point first second third zero
          firstAvoid secondAvoid thirdAvoid with
        | inl signs => exact (positive signs).elim
        | inr signs => exact (negative signs).elim

end Purelib.Geometry.Triangles.Crossing
