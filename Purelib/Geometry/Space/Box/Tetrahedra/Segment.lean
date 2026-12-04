module

public import Purelib.Data.Rat.Interval.AffineClip
public import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Tactic.Ring

/-!
# Exact rational segment clipping in a box tetrahedron

The four original barycentric weights along the segment are affine clock
inequalities. Their simultaneous clip retains the original directed
clock, including segments or singleton contacts on a shared boundary.
-/

namespace Purelib.Geometry.Space.Box

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- A closed spatial box contains the full unit-clock segment between two of its points. -/
public theorem segmentPoint_contains (box : Box) {first last : Fin 3 → Rational}
    (start : box.Contains first) (finish : box.Contains last) {time : Rational}
    (lower : 0 ≤ time) (upper : time ≤ 1) : box.Contains (segmentPoint first last time) := by
  intro axis
  let bound := box.axis axis
  have remaining := Arithmetic.sub_nonneg_direct upper
  have affine : segmentPoint first last time axis = (1 - time) * first axis + time * last axis := by
    unfold segmentPoint
    ring1
  have lowerWeighted := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (start axis).1 remaining)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (finish axis).1 lower)
  have upperWeighted := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (start axis).2 remaining)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (finish axis).2 lower)
  have constant (value : Rational) : (1 - time) * value + time * value = value := by ring1
  rw [constant bound.lower] at lowerWeighted
  rw [constant bound.upper] at upperWeighted
  exact ⟨lowerWeighted.trans_eq affine.symm, affine.trans_le upperWeighted⟩

/-- Clip the original segment to the four membership inequalities of the specified tetrahedron.

For a proper box the returned tests give a location in that exact original
tetrahedron at every accepted clock, via `locateTetrahedronAt`.
-/
public def clipTetrahedron (box : Box) (index : Fin 6) (first last : Fin 3 → Rational) (domain : Interval) :
    domain.Clip (fun time => ∀ slot, 0 ≤ box.tetrahedronWeights index (segmentPoint first last time) slot) :=
  let start := box.tetrahedronWeights index first
  let finish := box.tetrahedronWeights index last
  (domain.clipAffines start (fun slot => finish slot - start slot)).transport fun time =>
    ⟨fun all slot => (box.tetrahedronWeights_segment index first last time slot).symm ▸ all slot,
     fun all slot => (box.tetrahedronWeights_segment index first last time slot) ▸ all slot⟩

end Purelib.Geometry.Space.Box
