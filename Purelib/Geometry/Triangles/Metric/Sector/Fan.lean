module

public import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Intrinsic openings of convex metric sector fans -/

public section

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Geometry.Plane
open Point
open Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List

/-- An ordered positive sector fan inside the first ray's strict half-plane has only its endpoint opening.

The first original ray is the included end of the half-plane. All terminal
rays are strictly to its left, and adjacent sectors use positively
proportional copies of their actual shared ray. Every later initial ray
therefore excludes the first ray. This derives unique half-open ownership
and the exact lift of the endpoint opening, independently of the number
and position of the interior rays.
-/
theorem lifted_sum_of_halfPlane {form : Gram Rational} {count : Nat} (positive : form.Positive)
    (sectors : Fin (count + 1) → Sector form)
    (factors : Fin count → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index, (sectors index.succ).corner.left =
      Vector.scale (factors index) (sectors index.castSucc).corner.right)
    (inside : ∀ index, 0 < positionDeterminant (sectors 0).corner.left (sectors index).corner.right) :
    let first := (sectors 0).corner
    let last := (sectors (Fin.last count)).corner
    Lifted.sum positive.2 (fun index => (sectors index).lifted positive) (List.ofFn id) =
      Lifted.positiveTurn positive.2
        (form.direction positive first.left last.right first.vectors_nonzero.1 last.vectors_nonzero.2) := by
  let cut := (sectors 0).corner.left
  let final := (sectors (Fin.last count)).corner
  let endpoint := form.direction positive cut final.right
    (sectors 0).corner.vectors_nonzero.1 final.vectors_nonzero.2
  have first : (sectors 0).Contains cut := by
    exact ⟨(show positionDeterminant cut cut = 0 by unfold positionDeterminant; ring0).symm ▸ le_rfl, inside 0⟩
  have unique (index : Fin (count + 1)) (_member : index ∈ List.ofFn id)
      (member : (sectors index).Contains cut) : index = 0 := by
    by_cases atStart : index.val = 0
    · exact Fin.ext atStart
    · have bound := index.isLt
      let previous : Fin count := ⟨index.val - 1, by omega0⟩
      have current : previous.succ = index := by apply Fin.ext; change index.val - 1 + 1 = index.val; omega0
      have outside := member.1
      rewrite [← current, joined previous] at outside
      have opposite :
          positionDeterminant (Vector.scale (factors previous) (sectors previous.castSucc).corner.right) cut =
            -(factors previous * positionDeterminant cut (sectors previous.castSucc).corner.right) := by
        unfold positionDeterminant Vector.scale
        ring0
      rewrite [opposite] at outside
      have negative := Arithmetic.neg_lt_neg_direct (Arithmetic.mul_pos_direct
        (factorPositive previous) (inside previous.castSucc))
      change -(factors previous * positionDeterminant cut (sectors previous.castSucc).corner.right) < 0 at negative
      exact False.elim (negative.2 outside)
  have full := lifted_sum_open_of_cover positive sectors id factors factorPositive joined
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)) 0
    (OfFn.Basic.mem_ofFn.mpr ⟨0, rfl⟩) first unique
  change Lifted.sum positive.2 _ (List.ofFn id) =
    Lifted.compose (Lifted.positiveTurn positive.2 endpoint)
      (Lifted.integerTurns positive.2 (if Direction.Before Direction.one endpoint then 0 else 1)) at full
  have endpointPositive := form.direction_im_pos positive cut final.right
    (sectors 0).corner.vectors_nonzero.1 final.vectors_nonzero.2 (inside (Fin.last count))
  have distinct : endpoint ≠ Direction.one := by
    intro equal
    change 0 < endpoint.value.im at endpointPositive
    rewrite [equal] at endpointPositive
    exact (by decide : ¬ (0 : Rational) < 0) endpointPositive
  rewrite [ite_eq_left ((Direction.one_before_iff endpoint).mpr distinct)] at full
  change _ = Lifted.compose _ (Lifted.zero positive.2) at full
  exact full.trans (Lifted.compose_zero positive.2 _)

end Purelib.Geometry.Triangles.Metric.Sector
