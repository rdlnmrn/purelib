module

public import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Geometry.Triangles.BoxSeparation
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Rational triangle edge parameters and weighted segment exits -/

public section

namespace Purelib.Geometry.Triangles.LiesOnTriangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Determinant (positionDeterminant)
open Purelib.Geometry.Triangles.Crossing (side)

/-- At an original bounded edge, retain the two original endpoint weights and a zero third weight. -/
theorem Weights.of_edge_parameter {point first second third : Point Rational} {t : Rational}
    (lower : 0 ≤ t) (upper : t ≤ 1)
    (readback : Affine.affineCombination (1 - t) first t second = point ∨
      Affine.affineCombination (1 - t) second t third = point ∨
      Affine.affineCombination (1 - t) third t first = point) :
    ∃ edge : Weights point first second third,
      edge.firstWeight = 0 ∨ edge.secondWeight = 0 ∨ edge.thirdWeight = 0 := by
  have complement := Arithmetic.sub_nonneg_direct upper
  rcases readback with edge | edge | edge
  · refine ⟨⟨⟨1 - t, complement⟩, ⟨t, lower⟩, ⟨0, le_rfl⟩, by ring1, ?_⟩, Or.inr (Or.inr rfl)⟩
    refine Eq.trans ?_ edge
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
  · refine ⟨⟨⟨0, le_rfl⟩, ⟨1 - t, complement⟩, ⟨t, lower⟩, by ring1, ?_⟩, Or.inl rfl⟩
    refine Eq.trans ?_ edge
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
  · refine ⟨⟨⟨t, lower⟩, ⟨0, le_rfl⟩, ⟨1 - t, complement⟩, by ring1, ?_⟩, Or.inr (Or.inl rfl)⟩
    refine Eq.trans ?_ edge
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1

/-- A zero barycentric weight locates the point on an original ordered edge.

The other two weights give a bounded rational parameter on the kept edge,
including either vertex and cases where original vertices coincide.
-/
theorem Weights.edge_parameter {point first second third : Point Rational}
    (weights : Weights point first second third)
    (onEdge : weights.firstWeight = 0 ∨ weights.secondWeight = 0 ∨ weights.thirdWeight = 0) :
    ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      (Affine.affineCombination (1 - t) first t second = point ∨
       Affine.affineCombination (1 - t) second t third = point ∨
       Affine.affineCombination (1 - t) third t first = point) := by
  dsimp only [Weights.firstWeight, Weights.secondWeight, Weights.thirdWeight] at onEdge ⊢
  rcases onEdge with firstZero | secondZero | thirdZero
  · have complement : 1 - weights.thirdWeight = weights.secondWeight := by
      rw [← weights.normalized, firstZero]
      ring1
    refine ⟨weights.thirdWeight, weights.thirdNonnegative,
      Arithmetic.le_of_sub_nonneg_direct (complement.symm ▸ weights.secondNonnegative),
      Or.inr (Or.inl ?_)⟩
    refine Eq.trans ?_ weights.readback
    rw [complement, firstZero]
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
  · have complement : 1 - weights.firstWeight = weights.thirdWeight := by
      rw [← weights.normalized, secondZero]
      ring1
    refine ⟨weights.firstWeight, weights.firstNonnegative,
      Arithmetic.le_of_sub_nonneg_direct (complement.symm ▸ weights.thirdNonnegative),
      Or.inr (Or.inr ?_)⟩
    refine Eq.trans ?_ weights.readback
    rw [complement, secondZero]
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
  · have complement : 1 - weights.secondWeight = weights.firstWeight := by
      rw [← weights.normalized, thirdZero]
      ring1
    refine ⟨weights.secondWeight, weights.secondNonnegative,
      Arithmetic.le_of_sub_nonneg_direct (complement.symm ▸ weights.firstNonnegative), Or.inl ?_⟩
    refine Eq.trans ?_ weights.readback
    rw [complement, thirdZero]
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1

/-- The segment to an excluded point has a weighted witness on one of the original edges.

For a nonzero-area triangle read the original bounded affine exit in its
original ordered barycentric weights. For a zero-area triangle the start
already lies on one of its original edges, so it supplies the exit at zero.
-/
theorem Weights.segment_exit {start finish first second third : Point Rational}
    (inside : Weights start first second third) (outside : ¬ LiesOnTriangle finish first second third) :
    ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      ∃ edge : Weights (Affine.affineCombination (1 - time) start time finish) first second third,
        edge.firstWeight = 0 ∨ edge.secondWeight = 0 ∨ edge.thirdWeight = 0 := by
  by_cases zero : side third first second = 0
  · have pointAtZero : Affine.affineCombination (1 - (0 : Rational)) start 0 finish = start := by
      apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
    refine ⟨0, le_rfl, by decide, ?_⟩
    rw [pointAtZero]
    obtain ⟨t, lower, upper, readback⟩ := zero_area_edge zero inside.contains
    exact Weights.of_edge_parameter lower upper readback
  · have same : side third first second =
        positionDeterminant (Vector.displacement third first) (Vector.displacement third second) := by
      dsimp only [side, positionDeterminant, Vector.displacement]
      ring1
    have nonzero : positionDeterminant (Vector.displacement third first) (Vector.displacement third second) ≠ 0 :=
      fun vanishes => zero (same.trans vanishes)
    obtain ⟨s, t, sLower, sUpper, tLower, tUpper, readback⟩ :=
      BoxSeparation.segment_exit_of_nonzero_area start finish first second third nonzero inside.contains outside
    refine ⟨s, sLower, sUpper, Weights.of_edge_parameter tLower tUpper ?_⟩
    rcases readback with firstEdge | secondEdge | thirdEdge
    · exact Or.inl firstEdge.symm
    · exact Or.inr (Or.inl secondEdge.symm)
    · exact Or.inr (Or.inr thirdEdge.symm)

end Purelib.Geometry.Triangles.LiesOnTriangle
