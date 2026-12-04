module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Coordinates
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Spatial triangle area and convex weights under strict edge subdivision -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The cross product of the actual directed edges at the first triangle corner. -/
@[expose] public def areaVector (first last opposite : Vector3 Rational) : Vector3 Rational :=
  Vector3.cross (Vector3.displacement first last) (Vector3.displacement first opposite)

/-- A spatial triangle has a nonzero cross product of its original directed edges. -/
public abbrev Nondegenerate (first last opposite : Vector3 Rational) : Prop :=
  areaVector first last opposite ≠ ⟨0, 0, 0⟩

/-- A cyclic move keeps the same spatial area vector of a triangle. -/
public theorem areaVector_rotate (first last opposite : Vector3 Rational) :
    areaVector last opposite first = areaVector first last opposite := by
  apply Vector3.ext <;> unfold areaVector Vector3.displacement Vector3.cross <;> ring1

/-- The left child scales the original area vector by its exact strict edge clock. -/
public theorem areaVector_first (first last opposite : Vector3 Rational) (clock : Rational) :
    areaVector first (segmentPoint first last clock) opposite =
      Vector3.scale clock (areaVector first last opposite) := by
  apply Vector3.ext <;>
    unfold areaVector segmentPoint Vector3.displacement Vector3.cross Vector3.scale Vector3.add <;> ring1

/-- The right child scales the original area vector by the complementary edge interval. -/
public theorem areaVector_last (first last opposite : Vector3 Rational) (clock : Rational) :
    areaVector (segmentPoint first last clock) last opposite =
      Vector3.scale (1 - clock) (areaVector first last opposite) := by
  apply Vector3.ext <;>
    unfold areaVector segmentPoint Vector3.displacement Vector3.cross Vector3.scale Vector3.add <;> ring1

/-- Strict segment membership retains an actual rational interior clock and its position. -/
public abbrev StrictEdgePoint (first last sample : Vector3 Rational) : Prop :=
  ∃ clock, (0 < clock ∧ clock < 1) ∧ sample = segmentPoint first last clock

/-- Reversing the original edge changes the clock to its exact complement. -/
public theorem StrictEdgePoint.reverse {first last sample : Vector3 Rational}
    (inside : StrictEdgePoint first last sample) :
    StrictEdgePoint last first sample := by
  obtain ⟨clock, positive, read⟩ := inside
  have upper : 1 - clock < 1 :=
    (Arithmetic.sub_lt_sub_left_direct positive.1 1).trans_eq (by ring1)
  refine ⟨1 - clock, ⟨Arithmetic.sub_pos_direct positive.2, upper⟩, read.trans ?_⟩
  apply Vector3.ext <;> unfold segmentPoint Vector3.scale Vector3.add <;> ring1

/-- A nonzero rational scale preserves a vector with a nonzero coordinate. -/
private theorem scale_ne_zero (normal : Vector3 Rational) (nonzero : normal ≠ ⟨0, 0, 0⟩) (factor : Rational)
    (positive : 0 < factor) : Vector3.scale factor normal ≠ ⟨0, 0, 0⟩ := by
  intro zero
  apply nonzero
  have cancel (value : Rational) (empty : factor * value = 0) : value = 0 := by
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    calc
      _ = factor * value := mul_comm _ _
      _ = 0 := empty
      _ = 0 * factor := by ring1
  exact Vector3.ext (cancel normal.t (congrArg Vector3.t zero))
    (cancel normal.r (congrArg Vector3.r zero)) (cancel normal.s (congrArg Vector3.s zero))

/-- A strict edge subdivision of a nondegenerate spatial triangle has two nondegenerate children. -/
public theorem Nondegenerate.split {first last opposite sample : Vector3 Rational}
    (parent : Nondegenerate first last opposite) (inside : StrictEdgePoint first last sample) :
    Nondegenerate first sample opposite ∧ Nondegenerate sample last opposite := by
  obtain ⟨clock, strict, read⟩ := inside
  subst sample
  constructor
  · intro zero
    exact scale_ne_zero _ parent clock strict.1 ((areaVector_first first last opposite clock).symm.trans zero)
  · intro zero
    exact scale_ne_zero _ parent (1 - clock) (Arithmetic.sub_pos_direct strict.2)
      ((areaVector_last first last opposite clock).symm.trans zero)

/-- Convex weights of both original points interpolate to weights for their exact segment point.

The same original triangle and weight index are used on both sides of the affine mix.
-/
public def Coordinates.segment {corners : Fin 3 → Vector3 Rational} {first last : Vector3 Rational}
    (left : Coordinates corners first) (right : Coordinates corners last) (clock : Rational)
    (lower : 0 ≤ clock) (upper : clock ≤ 1) : Coordinates corners (segmentPoint first last clock) := by
  let weights := fun slot => (1 - clock) * left.val.val slot + clock * right.val.val slot
  have complement : 0 ≤ 1 - clock := Arithmetic.sub_nonneg_direct upper
  have nonnegative (slot : Fin 3) : 0 ≤ weights slot :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct complement (left.val.property.1 slot))
        (Arithmetic.mul_nonneg_direct lower (right.val.property.1 slot)))
  have normalized : sumFin weights = 1 := by
    unfold weights
    rw [sumFin_add, sumFin_mul_left, sumFin_mul_left, left.val.property.2, right.val.property.2]
    ring1
  refine ⟨⟨weights, nonnegative, normalized⟩, ?_⟩
  have coordinate (get : Vector3 Rational → Rational)
      (read : ∀ coefficients, get (trianglePosition corners coefficients) =
        sumFin (fun slot => coefficients slot * get (corners slot))) :
      get (trianglePosition corners weights) = (1 - clock) * get first + clock * get last := by
    rw [read]
    have distribute := sumFin_congr (fun slot => show weights slot * get (corners slot) =
      (1 - clock) * (left.val.val slot * get (corners slot)) +
        clock * (right.val.val slot * get (corners slot)) by unfold weights; ring1)
    rw [distribute, sumFin_add, sumFin_mul_left, sumFin_mul_left, ← read, ← read, left.property, right.property]
  exact Vector3.ext (coordinate Vector3.t (fun _ => rfl)) (coordinate Vector3.r (fun _ => rfl))
    (coordinate Vector3.s (fun _ => rfl))


/-- Interpolate the original normalized coordinate rows to read their exact spatial segment. -/
public theorem Coordinates.segment_position {corners : Fin 3 → Vector3 Rational} {first last : Vector3 Rational}
    (left : Coordinates corners first) (right : Coordinates corners last) (clock : Rational)
    (lower : 0 ≤ clock) (upper : clock ≤ 1) :
    trianglePosition corners (fun slot => (1 - clock) * left.val.val slot + clock * right.val.val slot) =
      segmentPoint first last clock :=
  (left.segment right clock lower upper).property

end Purelib.Geometry.Surfaces.Triangulation.AffineCut
