module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area
public import Purelib.Geometry.Triangles.Containment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The exact closed triangle containing a point of a retained target grid cell -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Plane.Point.Affine (affineCombinationThree)

/-- Locate the original half of a proper rectangle, retaining the diagonal tie in the lower half. -/
public def locateCellTriangle (cell : Box) (proper : cell.Proper) (query : Point Rational)
    (inside : cell.Contains ⟨query.x, query.y⟩) :
    {upper : Bool // let q := cellTriangle cell upper; LiesOnTriangle query q.t q.r q.s} := by
  let width := cell.xUpper - cell.xLower
  let height := cell.yUpper - cell.yLower
  let u := (query.x - cell.xLower) / width
  let v := (query.y - cell.yLower) / height
  have widthPos : 0 < width := Arithmetic.sub_pos_direct proper.1
  have heightPos : 0 < height := Arithmetic.sub_pos_direct proper.2
  have left : 0 ≤ u := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.1) widthPos.le
  have bottom : 0 ≤ v := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.2.2.1) heightPos.le
  have right : u ≤ 1 := (Field.div_le_iff_pos widthPos).mpr
    ((Arithmetic.sub_le_sub_right_direct inside.2.1 cell.xLower).trans_eq (by ring1))
  have top : v ≤ 1 := (Field.div_le_iff_pos heightPos).mpr
    ((Arithmetic.sub_le_sub_right_direct inside.2.2.2 cell.yLower).trans_eq (by ring1))
  have horizontal : cell.xLower + u * (cell.xUpper - cell.xLower) = query.x := by
    unfold u
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ widthPos.ne']
    ring1
  have vertical : cell.yLower + v * (cell.yUpper - cell.yLower) = query.y := by
    unfold v
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ heightPos.ne']
    ring1
  if diagonal : u + v ≤ 1 then
    refine ⟨false, LiesOnTriangle.ofWeights _ _ _ _ (1 - (u + v)) u v
      (Arithmetic.sub_nonneg_direct diagonal) left bottom (by ring1) ?_⟩
    apply Point.ext
    · change (1 - (u + v)) * cell.xLower + u * cell.xUpper + v * cell.xLower = _
      exact (show _ = cell.xLower + u * (cell.xUpper - cell.xLower) by ring1).trans horizontal
    · change (1 - (u + v)) * cell.yLower + u * cell.yLower + v * cell.yUpper = _
      exact (show _ = cell.yLower + v * (cell.yUpper - cell.yLower) by ring1).trans vertical
  else
    have above : 1 ≤ u + v := (Arithmetic.lt_of_not_ge_direct diagonal).le
    refine ⟨true, LiesOnTriangle.ofWeights _ _ _ _ (u + v - 1) (1 - u) (1 - v)
      (Arithmetic.sub_nonneg_direct above) (Arithmetic.sub_nonneg_direct right) (Arithmetic.sub_nonneg_direct top)
      (by ring1) ?_⟩
    apply Point.ext
    · change (u + v - 1) * cell.xUpper + (1 - u) * cell.xLower + (1 - v) * cell.xUpper = _
      exact (show _ = cell.xLower + u * (cell.xUpper - cell.xLower) by ring1).trans horizontal
    · change (u + v - 1) * cell.yUpper + (1 - u) * cell.yUpper + (1 - v) * cell.yLower = _
      exact (show _ = cell.yLower + v * (cell.yUpper - cell.yLower) by ring1).trans vertical

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
