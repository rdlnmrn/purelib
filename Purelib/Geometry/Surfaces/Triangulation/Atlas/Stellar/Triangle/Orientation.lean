module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Data.Rat.Interval.Partition
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Geometry.Triangles.BarycentricSquare
public import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Geometry.Triangles.ClippedTriangle
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Positive triangle coordinates retaining the original signed sides -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Determinant (positionDeterminant)
open Affine (affineCombination)
open Purelib.Geometry.Triangles.BarycentricSquare (reverseVertex)
open Purelib.Geometry.Triangles.ClippedTriangle (toCanonical)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Surface.Triangulation.Corner (nextPosition)

/-- The signed double area in the original three vertex occurrences. -/
public def directedArea (vertices : Fin 3 → Point Rational) : Rational :=
  positionDeterminant (Vector.displacement (vertices 0) (vertices 1))
    (Vector.displacement (vertices 0) (vertices 2))

/-- Translate a normalized vertex slot back to the exact original vertex slot. -/
@[expose] public def orientationSlot (reversed : Bool) (slot : Fin 3) : Fin 3 :=
  if reversed then reverseVertex slot else slot

set_option genInjectivity false in
/-- A positive parameter triangle with the exact readback of the original signed vertex order. -/
public structure Orientation (vertices : Fin 3 → Point Rational) where
  /-- The strictly positively oriented parameter triangle. -/
  triangle : Triangle
  /-- Vertex slots one and two were exchanged exactly when this bit is true. -/
  reversed : Bool
  /-- Every normalized vertex keeps its exact original occurrence. -/
  vertex_eq : ∀ slot, triangle.vertex slot = vertices (orientationSlot reversed slot)

namespace Orientation

variable {vertices : Fin 3 → Point Rational}

/-- The sign relating the actual original directed area to the positive parameter triangle. -/
@[expose] public def factor (saved : Orientation vertices) : Rational :=
  if saved.reversed then -1 else 1

/-- In the positive triangle, the side opposite an original directed side uses its exact reversed successor. -/
@[expose] public def side (saved : Orientation vertices) (original : Fin 3) : Fin 3 :=
  if saved.reversed then reverseVertex (nextPosition original) else original

/-- The two original endpoint clocks in the positive parameter triangle. -/
@[expose] public def clocks (saved : Orientation vertices) : ClockCell :=
  if saved.reversed then ⟨1, 0⟩ else ⟨0, 1⟩

/-- Both original endpoint clocks are in the parameter side's closed unit interval. -/
public theorem clocks_inside (saved : Orientation vertices) :
    (0 ≤ saved.clocks.start ∧ saved.clocks.start ≤ 1) ∧
      (0 ≤ saved.clocks.finish ∧ saved.clocks.finish ≤ 1) := by
  cases sign : saved.reversed
  · have read : saved.clocks = ⟨0, 1⟩ := by unfold clocks; rw [sign]; rfl
    rw [read]
    decide +kernel
  · have read : saved.clocks = ⟨1, 0⟩ := by unfold clocks; rw [sign]; rfl
    rw [read]
    decide +kernel

/-- The mapped side and clock agree with every original rational affine side parameter. -/
public theorem edge_eq (saved : Orientation vertices) (original : Fin 3) (time : Rational) :
    saved.triangle.edge (saved.side original)
        ((1 - time) * saved.clocks.start + time * saved.clocks.finish) =
      affineCombination (1 - time) (vertices original) time (vertices (nextPosition original)) := by
  cases saved with
  | mk triangle reversed read =>
    cases reversed
    · change affineCombination (1 - ((1 - time) * 0 + time * 1)) (triangle.vertex original)
        ((1 - time) * 0 + time * 1) (triangle.vertex (nextPosition original)) = _
      rw [show triangle.vertex original = vertices original from read original,
        show triangle.vertex (nextPosition original) = vertices (nextPosition original) from read _]
      apply Point.ext <;> simp only [affineCombination] <;> ring1
    · let swapped := reverseVertex (nextPosition original)
      have first : ∀ original : Fin 3, reverseVertex (reverseVertex (nextPosition original)) =
          nextPosition original := by decide +kernel
      have last : ∀ original : Fin 3, reverseVertex (nextPosition (reverseVertex (nextPosition original))) =
          original := by decide +kernel
      have start : triangle.vertex swapped = vertices (nextPosition original) :=
        (read swapped).trans (congrArg vertices (first original))
      have finish : triangle.vertex (nextPosition swapped) = vertices original :=
        (read (nextPosition swapped)).trans (congrArg vertices (last original))
      change affineCombination (1 - ((1 - time) * 1 + time * 0)) (triangle.vertex swapped)
        ((1 - time) * 1 + time * 0) (triangle.vertex (nextPosition swapped)) = _
      rw [start, finish]
      apply Point.ext <;> simp only [affineCombination] <;> ring1

/-- The exact signed area in its original order is the parameter area times the retained sign. -/
public theorem signedArea_eq (saved : Orientation vertices) :
    saved.factor * coordinateTriangleArea (toCanonical saved.triangle.first)
        (toCanonical saved.triangle.second) (toCanonical saved.triangle.third) =
      coordinateTriangleArea (toCanonical (vertices 0)) (toCanonical (vertices 1))
        (toCanonical (vertices 2)) := by
  cases saved with
  | mk triangle reversed read =>
    have first : triangle.first = vertices (orientationSlot reversed 0) := read 0
    have second : triangle.second = vertices (orientationSlot reversed 1) := read 1
    have third : triangle.third = vertices (orientationSlot reversed 2) := read 2
    unfold factor
    rw [first, second, third]
    cases reversed
    · exact Purelib.Data.Rat.Fraction.Field.one_mul _
    · change -1 * coordinateTriangleArea (toCanonical (vertices 0)) (toCanonical (vertices 2))
        (toCanonical (vertices 1)) = _
      simp only [coordinateTriangleArea, toCanonical, Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1

set_option genInjectivity false in
/-- The exact original nondegenerate orientation or the original zero-area obstruction. -/
public inductive Outcome (vertices : Fin 3 → Point Rational) where
  /-- The geometry supplies a positive parameter triangle and the original orientation. -/
  | oriented (saved : Orientation vertices)
  /-- This exact ordered input has zero signed area. -/
  | zero (flat : directedArea vertices = 0)

/-- Orient the same three vertices, retaining the exact original order and degeneracies. -/
public def inspect (vertices : Fin 3 → Point Rational) : Outcome vertices :=
  if positive : 0 < directedArea vertices then
    let triangle : Triangle := ⟨vertices 0, vertices 1, vertices 2, positive⟩
    .oriented ⟨triangle, false, by
      intro slot
      rcases Purelib.Data.Fin.Cases.three slot with rfl | rfl | rfl <;> rfl⟩
  else if negative : directedArea vertices < 0 then
    have reversed : positionDeterminant (Vector.displacement (vertices 0) (vertices 2))
        (Vector.displacement (vertices 0) (vertices 1)) = -directedArea vertices := by
      simp only [directedArea, positionDeterminant]
      ring1
    have upright : 0 < positionDeterminant (Vector.displacement (vertices 0) (vertices 2))
        (Vector.displacement (vertices 0) (vertices 1)) := by
      rw [reversed]
      exact (show (0 : Rational) = -0 by ring1).trans_lt (Arithmetic.neg_lt_neg_direct negative)
    let triangle : Triangle := ⟨vertices 0, vertices 2, vertices 1, upright⟩
    .oriented ⟨triangle, true, by
      intro slot
      rcases Purelib.Data.Fin.Cases.three slot with rfl | rfl | rfl <;> rfl⟩
  else .zero (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct positive)
    (Arithmetic.le_of_not_gt_direct negative))

end Orientation
end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
