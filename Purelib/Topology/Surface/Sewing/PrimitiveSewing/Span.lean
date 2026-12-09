module

public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Data.Fin
import Purelib.Data.List.Append
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The relative primitive diameter of the original sewn assembly -/

namespace Purelib.Topology.Surface.Sewing.PrimitiveSewing

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_nonnegative normSq_le_coordinateLength_sq)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Cut.Patch.CutPatch (Assembly)
open Purelib.Topology.Surface.Sewing.VertexSewing.EndpointGluing (left)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)

/-- The coordinate length is subadditive for the original Gaussian components. -/
private theorem length_add_le (first last : Canonical) :
    coordinateLength (first + last) ≤ coordinateLength first + coordinateLength last := by
  have real := Rat.Bounds.Abs.abs_add_le_direct first.re last.re
  have imaginary := Rat.Bounds.Abs.abs_add_le_direct first.im last.im
  change Rat.Fraction.abs (first.re + last.re) + Rat.Fraction.abs (first.im + last.im) ≤ _
  exact (Arithmetic.add_le_add_direct real imaginary).trans_eq (by unfold coordinateLength; ring1)

/-- The coordinate length of a displacement is independent of the direction used to read it. -/
private theorem length_sub_swap (first last : Canonical) :
    coordinateLength (first - last) = coordinateLength (last - first) := by
  have opposite : first - last = -(last - first) := by ring1
  rw [opposite]
  change Rat.Fraction.abs (-(last - first).re) + Rat.Fraction.abs (-(last - first).im) = _
  exact congrArg₂ (· + ·) (Rat.Bounds.Abs.abs_neg_direct _) (Rat.Bounds.Abs.abs_neg_direct _)

namespace EndpointGluing

variable {firstCount secondCount : Nat}

/-- The untranslated right position in the full concatenated vector gets the original common shift. -/
public theorem concatenate_right (first : PrimitiveValues firstCount) (second : PrimitiveValues secondCount)
    (shift : Canonical) (index : Fin secondCount) :
    concatenate first second shift (Fin.natAdd firstCount index) = second index + shift := by
  rw [concatenate, vectorOfFn_apply]
  have outside : ¬(Fin.natAdd firstCount index).val < firstCount :=
    Nat.not_lt_of_ge (Nat.le_add_right firstCount index.val)
  rw [dite_eq_right outside]
  exact congrArg (fun position : Fin secondCount => second position + shift)
    (Fin.ext (Nat.add_sub_cancel_left firstCount index.val))

/-- The joined vector adds the two original relative diameter bounds.

Pairs of indices in the same block use that block's exact difference.
A cross-block pair crosses the one retained seam reference, using one
displacement from each original bank.
-/
public theorem concatenate_span_le (first : PrimitiveValues firstCount) (second : PrimitiveValues secondCount)
    (firstJoint : Fin firstCount) (secondJoint : Fin secondCount)
    {firstSpan secondSpan : Rational}
    (firstBound : ∀ a b, coordinateLength (first b - first a) ≤ firstSpan)
    (secondBound : ∀ a b, coordinateLength (second b - second a) ≤ secondSpan) :
    let joined := concatenate first second (first firstJoint - second secondJoint)
    ∀ a b, coordinateLength (joined b - joined a) ≤ firstSpan + secondSpan := by
  intro joined a b
  let shift := first firstJoint - second secondJoint
  have leftRead (index : Fin firstCount) : joined (Fin.castAdd secondCount index) = first index :=
    concatenate_left first second shift index
  have rightRead (index : Fin secondCount) : joined (Fin.natAdd firstCount index) = second index + shift :=
    concatenate_right first second shift index
  have firstNonnegative : 0 ≤ firstSpan :=
    (coordinateLength_nonnegative _).trans (firstBound firstJoint firstJoint)
  have secondNonnegative : 0 ≤ secondSpan :=
    (coordinateLength_nonnegative _).trans (secondBound secondJoint secondJoint)
  have crossed (x : Fin firstCount) (y : Fin secondCount) :
      coordinateLength (second y + shift - first x) ≤ firstSpan + secondSpan := by
    have displacement : second y + shift - first x =
        (first firstJoint - first x) + (second y - second secondJoint) := by dsimp [shift]; ring1
    exact (congrArg coordinateLength displacement).trans_le
      ((length_add_le _ _).trans (Arithmetic.add_le_add_direct (firstBound x firstJoint) (secondBound secondJoint y)))
  rcases Data.Fin.addCases_split a with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rcases Data.Fin.addCases_split b with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [leftRead, leftRead]
      exact (firstBound x y).trans ((show firstSpan = firstSpan + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) secondNonnegative))
    · rw [leftRead, rightRead]
      exact crossed x y
  · rcases Data.Fin.addCases_split b with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [leftRead, rightRead, length_sub_swap]
      exact crossed y x
    · rw [rightRead, rightRead]
      have displacement : second y + shift - (second x + shift) = second y - second x := by ring1
      exact (congrArg coordinateLength displacement).trans_le ((secondBound x y).trans
        ((show secondSpan = 0 + secondSpan by ring1).trans_le (Arithmetic.add_le_add_right_direct firstNonnegative _)))

end EndpointGluing

namespace CutPatch.Assembly

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {localValues : Fin faceCount → PrimitiveValues 3}
  {indices : List (Fin faceCount)} {boundary : List (OrientedEdge vertexCount)}
  {patch : CutPatch faces indices boundary}

set_option cleanup.letToHave false in
/-- The original assembly bounds relative primitive motion by its face count times a local span.

The proof follows the existing seam tree. A join uses the original
translation at its saved pair of endpoints and keeps both child spans.
-/
public theorem sample_span_le (assembly : Assembly faces patch) {localSpan : Rational}
    (localBound : ∀ face first last, coordinateLength (localValues face last - localValues face first) ≤ localSpan) :
    ∀ first last, coordinateLength ((sample localValues assembly).values last -
      (sample localValues assembly).values first) ≤ (indices.length : Rational) * localSpan := by
  induction assembly with
  | triangle face =>
    intro first last
    change coordinateLength (localValues face last - localValues face first) ≤ (1 : Rational) * localSpan
    exact (localBound face first last).trans_eq (Rat.Fraction.Field.one_mul localSpan).symm
  | @sew firstIndices lastIndices firstBoundary lastBoundary firstPatch lastPatch
      firstAssembly lastAssembly firstBase lastBase opposite seam firstIH lastIH =>
    let firstValues := (sample localValues firstAssembly).values
    let lastValues := (sample localValues lastAssembly).values
    let firstJoint := seam.firstLift.split.edge.finish
    let lastJoint := seam.secondLift.split.edge.start
    let shift := firstValues firstJoint - lastValues lastJoint
    let joined := EndpointGluing.concatenate firstValues lastValues shift
    intro first last
    change coordinateLength (joined last - joined first) ≤
      ((firstIndices ++ lastIndices).length : Rational) * localSpan
    have bound := EndpointGluing.concatenate_span_le firstValues lastValues firstJoint lastJoint
      firstIH lastIH first last
    exact bound.trans_eq (by rw [Data.List.Append.length_append, Rat.Fraction.Cast.natCast_add_direct]; ring1)

/-- The same relative bound controls the quadrance used by closed-word area requests. -/
public theorem sample_normSq_sub_le (assembly : Assembly faces patch) {localSpan : Rational}
    (localBound : ∀ face first last, coordinateLength (localValues face last - localValues face first) ≤ localSpan)
    (first last : Fin patch.count) :
    Gaussian.Norm.Basic.normSq ((sample localValues assembly).values last -
      (sample localValues assembly).values first) ≤ ((indices.length : Rational) * localSpan) ^ 2 :=
  (normSq_le_coordinateLength_sq _).trans (Arithmetic.pow_le_pow_direct (coordinateLength_nonnegative _)
    (sample_span_le assembly localBound first last) 2)

end CutPatch.Assembly
end Purelib.Topology.Surface.Sewing.PrimitiveSewing
