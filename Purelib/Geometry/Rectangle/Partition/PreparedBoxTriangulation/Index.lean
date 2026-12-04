module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.Ring

/-!
# The two original triangle occurrences of a rectangle

Read the lower and upper entries of the existing ordered triangulation
using their original rectangle index. Grouping a finite sum preserves
the two original entries of every rectangle.
-/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_cast sumFin_congr sumFin_product sumFin_succ)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)

/-- The requested lower or upper triangle at the same original rectangle index. -/
@[expose] def triangleIndex (boxes : List Box) (box : Fin boxes.length) (side : Fin 2) :
    Fin (boxTriangles boxes).length :=
  Fin.cast ((Nat.mul_comm boxes.length 2).trans (boxTriangles_length boxes).symm) (Fin.mkDivMod box side)

/-- The requested original triangle retains the same original rectangle in its readback. -/
theorem boxIndex_triangleIndex (boxes : List Box) (box : Fin boxes.length) (side : Fin 2) :
    boxIndex boxes (triangleIndex boxes box side) = box := by
  apply Fin.ext
  change (2 * box.val + side.val) / 2 = box.val
  rewrite [Division.mul_add_div (by decide), Division.div_eq_of_lt side.isLt, Nat.add_zero]
  rfl

/-- The requested triangle reads its original lower or upper corners in their original order. -/
theorem boxTriangles_get_triangleIndex (boxes : List Box) (box : Fin boxes.length) (side : Fin 2) :
    (boxTriangles boxes).get (triangleIndex boxes box side) =
      if side.val = 0 then lowerTriangle (boxes.get box) else upperTriangle (boxes.get box) := by
  rewrite [boxTriangles_get, boxIndex_triangleIndex]
  change (if (2 * box.val + side.val) % 2 = 0 then lowerTriangle (boxes.get box)
    else upperTriangle (boxes.get box)) = _
  rewrite [Remainder.mul_add_mod, Remainder.mod_eq_of_lt side.isLt]
  rfl

/-- An original ordered triangle sum is the sum of each rectangle's two original occurrences. -/
theorem sumFin_boxTriangles (boxes : List Box) (read : Fin (boxTriangles boxes).length → Rational) :
    sumFin read = sumFin (fun box : Fin boxes.length =>
      read (triangleIndex boxes box 0) + read (triangleIndex boxes box 1)) := by
  let dimension := (Nat.mul_comm boxes.length 2).trans (boxTriangles_length boxes).symm
  calc
    _ = sumFin (fun entry : Fin (boxes.length * 2) => read (Fin.cast dimension entry)) :=
      (sumFin_cast dimension read).symm
    _ = sumFin (fun box : Fin boxes.length =>
        sumFin (fun side : Fin 2 => read (triangleIndex boxes box side))) := sumFin_product _ _ _
    _ = _ := sumFin_congr (fun box => by
      rewrite [sumFin_succ, sumFin_succ]
      change read (triangleIndex boxes box 0) + (read (triangleIndex boxes box 1) + 0) = _
      ring1)

end Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
